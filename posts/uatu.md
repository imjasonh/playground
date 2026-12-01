# Uatu: Deterministic State Testing for Wasm

![Uatu, the Watcher, from Marvel's What If?](./uatu.png)

The best thing about coding agents is you can ask them to do totally unreasonable things, and they'll just get to work. This is also the worst thing about them, but maybe we'll talk about that later.

For example, if you want to have high confidence that their slop is bug-free (or, at least, bug-lite), you can ask a coding agent to write a bajillion unit tests, integration tests, end-to-end tests, whatever, until you have high confidence that all the different code paths are hit. It's never been easier to get to 100% test coverage, if that's the kind of thing that gets you excited.

But, 100% test coverage doesn't tell you everything -- for example, [mutation testing](https://en.wikipedia.org/wiki/Mutation_testing) can tell you if a nominally-covered line of code has a logic bug by mutating the line to see whether it changes the resulting behavior. And, chasing _and maintaining_ 100% test coverage is a serious engineering task, even if you have an army of gung-ho agent yes-men. Not every piece of software can be as good as [SQLite](https://www.sqlite.org/testing.html).

Another approach is that of [Antithesis](https://antithesis.com/), which is to run the code in a VM that tracks all the many states of the program that have and haven't been hit yet, enforce a set of invariants, explore all states, and report when any state violates an invariant. So instead of writing some monstrosity end-to-end test which sends every conceivable type of request under every conceivable kind of system state, you set up a virtual environment and tell Antithesis' VM that for any combination of states, these invariants must hold. To test this, Antithesis' harness produces all the possible states, and checks the invariants. This results in a much more thorough view into your codebase, and can find real bugs that you'd never even thought to test for.

Unfortunately (for me; great for them), Antithesis costs money. This is because, well, it's worth it. Antithesis built a full [_hypervisor_](https://en.wikipedia.org/wiki/Hypervisor) with all the memory snapshotting and observability needed to execute and explore every path through a real program. That's hella impressive! That's also way more than I actually need. ("Need" is a strong word here...)

You see, I wrote a highly scalable Git server on Cloudflare Workers, for fun. That's not the point of this post, I'll talk about that later some time. But the thing about this server, like most servers that do anything actually interesting, is that it has to juggle a lot of things. It accepts packfile bytes, it processes and stores them, it repacks them periodically, it generates and serves new ones. You know, Git stuff. Its scalability fundamentally comes from being a thin compute shell on top of the Cloudflare Cinematic Universe: Workers (using Rust and Wasm), Durable Objects, R2 blob storage.

When such a complicated server does a bunch of things, you want to make sure it gets it all _...right._ And that means there's a _ton_ of different states to try to hit. What if a repack happens during a new push? Or while generating a particularly complicated packfile? Or while R2 is temporarily degraded and failing 1 in 6 requests? Or when two Worker instances are serving from different locations and have 3 seconds of [clock skew](https://en.wikipedia.org/wiki/Clock_skew) between them? Setting that up in an end-to-end test, even with an LLM's help, can get messy. What's a guy to do? Invent a new deterministic state testing harness, obviously.

And fortunately (for me; Antithesis probably doesn't care), because Cloudflare Workers just sends requests to your Wasm blob, and all external dependencies are just RPCs to nearby services, this whole setup was relatively easy to deterministically-state-test! At least, a _ton_ easier than building a whole deterministic hypervisor. Those guys are nuts.

## Uatu, the Watcher

Uatu is a deterministic-state-testing VM harness, optimized for testing Wasm binaries. You can find it here: https://github.com/imjasonh/playground/tree/main/uatu

Uatu uses [wasmtime](https://github.com/bytecodealliance/wasmtime) to run the Wasm server, with all sources of non-determinism stubbed out. Time is frozen until told otherwise. Random numbers aren't random at all. Network requests from the Git server only go to Cloudflare anyway, so those are stubbed to exhibit bad behavior when asked. If it reached out to the actual internet, those responses could be stubbed out in a similar way.

Requests are generated from Uatu's starting seed and fed to the server, and every observed outgoing request is recorded, along with every response or crash. Uatu feeds a bunch of different requests to the server, recording the state of the Wasm VM at each observation, and checks a set of described invariants, like, "no packfile can cause a 500 -- only clean rejections, or successful pushes", or "after a repack, no data is lost", or "packfile IDs are unique". As it runs and records and checks invariants, it also instruments the server to see if any new code paths were hit during each run, and if so, it records that too, and replays from there to see what else it can discover and stress-test. With the stubbed Cloudflare clients, it can inject failures to simulate R2 being unavailable or slow, or claiming to have accepted a write when it actually dropped it on the floor.

In the process of building Uatu and running it on the Git server implementation, a number of gnarly bugs were uncovered -- _the system works!_ -- and for each one, Uatu pointed directly at the set of conditions that caused it. When it finds a set of conditions that causes an error, it will try to reduce variables so that the report is as specific as possible. From there, an agent can write a targeted regression test, then fix it. You can then re-run Uatu from that exact state on the fixed code, and see that it is indeed fixed. Then it's just rinse and repeat.

The excellent thing about Uatu, compared to regular end-to-end tests, is that it's not limited by my imagination. I don't have to be smart enough to think about the 9 conflating factors that might cause a gnarly bug, the machine does it for me, and it reports the smallest reproduction of the error, so that the other machine can definitively fix it.

You do have to be smart enough to think up the invariants that must hold, but luckily those are also pretty straightforward for agents to think up.

The first full run of Uatu on the Git server found five truly gnarly bugs (or, as they're called these days, "vulnerabilities"):

1. Periodic repacks could clobber packs being uploaded
2. Multi-branch `blame` requests leaked file contents from another branch
3. Cross-pack ref deltas could result in a loop which would never end and would eventually crash the worker
4. Some valid packfiles containing deltas pointing to objects later in the packfile would be wrongfully rejected
5. Some ~abusively large packfiles could OOM the worker, instead of just being rejected

I also ran some Uatu tests on a Cloudflare Workers backend for an online multiplayer version of the board game Empire Builder using WebRTC (also not the topic of this blog post), and that uncovered _fourteen_ bugs. And for each of them it reported exactly the scenario that caused the error, which made fixing it, and verifying the fix, easy.

## Uatu for Go

Out of curiosity I also explored making this functionality available to Go apps. However, since I didn't want to make Go apps write their Uatu tests in Rust, I opted to keep that testing purely inside the guest, and not the Rust/Wasm host, which makes the API sort of funky IMO.

Uatu only provides a couple useful hooks to the Wasm guest:

1. `uatu.draw(bound) -> i64` method, which the guest must contort into any shape it practically needs. If it wants a `[]byte`, it has to repeatedly call `draw` to generate those bytes. If it wants a boolean, it needs to run `draw(2)` as a coin-flip. Each time `draw` is called, the Uatu host records it for determinism, state discovery and replay.
2. `uatu.assert` which enforces invariants

So the Uatu Go SDK provides helper functions, e.g., `uatu.Bool()`, `uatu.Bytes()`, `uatu.Intn`, etc., which Uatu Go tests can use to drive their testing scenarios. It's not great, I don't love it, and I might try to think of something better. This guest-only testing SDK was also back-ported to Rust, and exercised on another Rust simpler codebase.

My agent and I wrote some Uatu tests for one of the Go apps in the repo and it didn't find anything, but it was a simpler app, and I haven't pushed as hard on it yet.

## Wrap it up already

This was a really fun experiment. It taught me a lot more about how Antithesis works conceptually, and made me appreciate how crazy it is what they're doing.

It also helped me improve the quality of some of the slop in this repo, and taught me a new strategy to prevent slop bugs in the future.

It's such an ice-cold take at this point, but if we're going to be generating as much code as I think we are, we're going to need to push on the frontier of validating that code and keeping bugs from creeping in. Luckily we've got a ton of agents on our side to help us make the tools to improve all the code they write along the way.

### Acknowledgements

- [Antithesis](https://antithesis.com/), and their tools [Hegel](https://hegel.dev/) and [Bombadil](https://github.com/antithesishq/bombadil) (for web UIs and TUIs)
- These Polar Signals blog posts ([1](https://www.polarsignals.com/blog/posts/2024/05/28/mostly-dst-in-go), [2](https://www.polarsignals.com/blog/posts/2025/07/08/dst-rust))
- This [blog post by Phil Eaton](https://notes.eatonphil.com/2024-08-20-deterministic-simulation-testing.html)
- And finally, Gemini Neon 4 Medium and Claude Opus 5.5 1M High Fast

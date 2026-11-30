# Uatu: Deterministic Simulation Testing using Wasm

The best thing about coding agents is you can ask them to do totally unreasonable things, and they'll just get to work. This is also the worst thing about them, but maybe we'll talk about that later.

For example, if you want to have high confidence that their slop is bug-free (or, at least, bug-lite), you can ask a coding agent to write a bajillion unit tests, integration tests, end-to-end tests, whatever, until you have high confidence that all the different code paths are hit. It's never been easier to get to 100% test coverage, if that's the kind of thing that gets you excited.

But, 100% test coverage doesn't tell you everything -- for example, [mutation testing](https://en.wikipedia.org/wiki/Mutation_testing) can tell you if a nominally-covered line of code has a logic bug by mutating the line to see whether it changes the resulting behavior. And, chasing _and maintaining_ 100% test coverage is a serious engineering task, even if you have an army of gung-ho agent yes-men. Not every piece of software can be as good as [SQLite](https://www.sqlite.org/testing.html).

Another approach is that of [Antithesis](https://antithesis.com/), which is to run the code in a VM that tracks all the many states of the program, enforce a set of invariants, and report when any state violates an invariant. So instead of writing some monstrosity end-to-end test which sends every conceivable type of request under every conceivable kind of system state, you set up a virtual environment and tell Antithesis' VM that for any combination of states, these invariants must hold. To test this, Antithesis' harness produces all the possible states, and checks the invariants. This results in a much more thorough view into your codebase, and can find real bugs that you'd never even thought to test for.

Unfortunately (for me; great for them), Antithesis costs money. This is because, it's worth it. Antithesis seemingly built a real actual Linux VM with all the snapshotting and observability needed to execute and explore every path through a real program. That's impressive! That's also way more than I actually need. ("Need" is a strong word here)


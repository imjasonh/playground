# Lean-verifying ESP32-C3 RISC-V Rust bootloader for Sigstore-verified OTA updates

A few weeks ago, DeepMind published [AlphaProof Code: Verifying Signal’s Security at the Machine-Code Level](https://google-deepmind.github.io/code-verification/), which describes a method for taking some security-sensitive code -- in this case, Signal's reference implementation -- and verifying that its security properties are sound.

Formal verification is having a bit of a ✨moment✨ in the AI era, for two reasons:

1. It's increasingly vital that we have a way to verify code that we didn't write and probably didn't read is correct, and
2. The gold-standard methods for formally verifying correctness, using relatively esoteric and dense languages like [Lean](https://lean-lang.org/), are becoming more accessible, since agents write it all anyway!

Eagle-eyed readers might spot a few problems though.

1. How can we ensure that the slop code written in a traditional programming language matches the formally verified version in Lean?
2. How can we ensure that the Lean version describes a _correct_ implementation?

I've seen a few half-hearted attempts to solve (1), by for example having an agent keep the real-code version and the formally verified version in sync using prompts and its judgment. This seems, to me, misguided. If you don't trust an agent to write the code correctly in the first place, so much that you make it write and formally verify a shadow copy of it, why do you trust its judgment in keeping the two copies in sync? Make it make sense.

This was why I was intrigued to hear about [AlphaProof Code](https://google-deepmind.github.io/code-verification/), which handles things another way. Instead of having two different copies, it compiles the real-code version to [machine code](https://en.wikipedia.org/wiki/Machine_code) in an [ELF file](https://en.wikipedia.org/wiki/Executable_and_Linkable_Format), then formally verifies that the machine code is sound.

This neatly resolves the fundamental issue, since both sides agree on the same artifact -- and it's the one that actually gets run. Some code, say in Rust, produces a binary, and Lean verifies that binary's instructions to prove mathematically that for all possible inputs, those exact machine code bytes satisfy a formal specification. The only thing to keep in sync is that the Rust code compiles to the same machine code (compilers can be convinced to produce reproducible outputs), and that Lean is verifying that same binary code.

I _had_ to try it out.

## Intro to Microcontrollers and Embedded Firmware

About 8 months ago, during my inter-work period, I got a simple ESP32 microcontroller board from Micro Center. [This one](https://www.microcenter.com/product/613822/inland-esp32-wroom-32d-module), if you're curious. I tinkered with it, sent it some code to blink a light, got it connected to my home WiFi to send data to the cloud, stuff like that.

At some point I got curious about how [IoT](https://en.wikipedia.org/wiki/Internet_of_things) devices do [OTA updates](https://en.wikipedia.org/wiki/Over-the-air_update), and discovered it was actually pretty simple, if you trusted a server to serve you blobs that you blindly downloaded and ran. Maybe you give the device a public key to trust, and the server signs the new blob with its private key. This works great, and [PKI](https://en.wikipedia.org/wiki/Public_key_infrastructure) is notoriously ~~simple and enjoyable~~ a nightmarish circus of flaming chainsaws you must juggle naked.

From my experience with [Sigstore](https://www.sigstore.dev/) I knew there was a better way. Instead of baking a public key into the device, you could bake in a trust policy, and sign the blob using a short-lived certificate based on a short-lived OIDC token minted from [your CI environment of choice](https://docs.sigstore.dev/quickstart/quickstart-ci/#using-cosign-within-your-ci-system). Sure, there's the problem of updating the trust policy, but that's ~~[basically solved](https://theupdateframework.io/)~~ another topic for another blog post.

So back in May I put all that together and wrote a [Rust firmware that supports Sigstore-signed OTA updates](https://github.com/imjasonh/esp32). If you tell it to update an image that my CI workflow didn't sign, it will refuse and keep on chugging. If your update is signed correctly, it downloads the new firmware, puts it into its inactive slot, points the bootloader at that slot, and reboots itself.

At the time, I thought to myself, _gosh this is probably the most secure IoT device on my network lol!_, and promptly abandoned the project.

Then I saw this AlphaProof Code paper and I knew I had to up my game. This laughably secure little dingus can be _way more laughably secure!_

## What the title of the blog post is referring to

After the AlphaProof paper I put an agent on the task of building a new OTA update Sigstore-verifying bootloader, which we would verify with Lean, using something like AlphaProof's process.

In accordance with the Old Laws, you can't start a project like this without buying a new microcontroller, and I settled on [this lil cutie, the ESP32-C3](https://www.seeedstudio.com/Seeed-XIAO-ESP32C3-p-5431.html), which is smaller than a postage stamp and has WiFi, [BLE](https://en.wikipedia.org/wiki/Bluetooth_Low_Energy), and even the tiniest lil buttons on it. It's $5, you should just get one. Tell them I sent you.

<p align="center"><img src="./esp32c3.png" title="Seeed Studio XIAO ESP32-C3, enlarged to show texture" width="20%"></img></p>

This chip uses [RISC-V](https://en.wikipedia.org/wiki/RISC-V) instead of the previous microcontroller's Xtensa 32-bit architecture. There's an [existing model of the RISC-V architecture in Lean](https://github.com/opencompl/sail-riscv-lean), but it turns out RISC-V is simple enough that the agent just wrote its own and test it against QEMU for all ~470M instructions the bootloader runs at startup.

So the agent got to work and chugged out _an ungodly amount of Lean_ -- >870k lines of it in total! -- to be able to prove everything from the ground up, including CRC32, ECDSA, Ed25519, SHA-256, Base64*, JSON parsing, TUF policies, CA certificate parsing, the works.

> *I didn't know at the time that base64 could even be that spicy, [...and yet](https://calif.io/java4shell)!

At the end of a few weeks of on-and-off Lean-proving, it was done: https://github.com/imjasonh/playground/pull/710 -- Behold! A fully Lean-proved bootloader with OTA update verification using Sigstore. Every CPU instruction accounted for in the proof (that it can).

It depends on a few third-party crates like [`ed25519_dalek`](https://docs.rs/ed25519-dalek/latest/ed25519_dalek/) and [`p256`](https://docs.rs/p256/latest/p256/), which it also Lean-verifies by extension, but since the Lean proof has to match exactly the binary that `cargo build` produces, updating any dependency means we have to regenerate the proof and re-prove it all, which takes a few hours.

Because I don't care at all about performance, I'm sure this thing is going to be hella-slow and hella-battery-hungry, and again, any updates to the code to fix that would require a multi-hour CI run, so don't hold your breath. I did actually see it boot and OTA-update a few times though, and that was enough for me.

Updating the trust policy to support other publishers is also technically feasible, but making that secure would require physically burning an [eFuse](https://en.wikipedia.org/wiki/EFuse) on the device, and that can't be undone, so I haven't bothered testing that. If Sigstore ever has to emergency-rotate their root of trust, maybe I'll give it a shot.

## Conclusion

I'm not going to be shipping my ultra-secure IoT device that does nothing practical to a store near you any time soon. But, it was definitely fun to play with and learn from. I hope you feel the same.

I've been enjoying playing with physical devices, and some of them even do things beyond blink lights and log serial output. Stay tuned to hear more about those.

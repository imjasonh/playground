# Lean-verifying ESP32-C3 Rust firmware for Sigstore-verified OTA updates

A few weeks ago, DeepMind published [AlphaProof Code: Verifying Signal’s Security at the Machine-Code Level](https://google-deepmind.github.io/code-verification/), which describes a method for taking some security sensitive code -- in this case, Signal's reference implementation -- and verifying that it's correct and bug-free.

Formal verification is having a bit of a ✨moment✨ in the AI era, for two reasons:

1. It's increasingly vital that we have a way to verify that code that we didn't write and probably didn't read is correct, and
2. The gold-standard methods for formally verifying correctness, using relatively esoteric and dense languages like [Lean](https://lean-lang.org/), is becoming more accessible, since agents write it all anyway!

Eagle-eyed readers might spot a few problems though.

1. How can we ensure that the slop code written in a traditional programming language matches the formally verified version in Lean?
2. How can we ensure that the Lean version describes a _correct_ implementation?

I've seen a few half-hearted attempts to solve (1), by for example having an agent keep the real-code version and the formally-verified version in sync using prompts and its judgement. This seems, to me, misguided. If you don't trust an agent to write the code correctly in the first place, so much that you make it write and formally-verify a shadow copy of it, why do you trust its judgment in keeping the two copies in sync? Make it make sense.

This was why I was intrigued to hear about [AlphaProof Code](https://google-deepmind.github.io/code-verification/), which handles things another way. Instead of having two different copies, it compiles the real-code version to [assembly code](https://en.wikipedia.org/wiki/Assembly_language), then formally-verifies that the assembly is sound.

This neatly resolves the fundamental issue, since both copies have a shared copy to agree on. Some code, say in Rust, produces assembly, and Lean verifies that assembly does not violate any logical conditions. The only thing to keep in sync is that the Rust code compiles to the same assembly (compilers can be convinced to produce reproducible outputs), and that Lean is verifying that same assembly.

I had to try it out.

### Intro to Microcontrollers and Embedded Firmware

About 8 months ago, during my inter-work period, I got a simple ESP32 microcontroller board from Micro Center. [This one](https://www.microcenter.com/product/613822/inland-esp32-wroom-32d-module), if you're curious. I tinkered with it, sent it some code to blink a light, got it connected to my home WiFi to send data to the cloud, stuff like that.

At some point I got curious about how [IoT](https://en.wikipedia.org/wiki/Internet_of_things) devices do [OTA updates](https://en.wikipedia.org/wiki/Over-the-air_update), and discovered it was actually pretty simple, if you trusted a server to serve you blobs that you blindly downloaded and ran. Maybe you give the device a public key to trust, and the server signs the new blob with its private key. This works great, and [PKI](https://en.wikipedia.org/wiki/Public_key_infrastructure) is notoriously ~simple and enjoyable~ a nightmarish circus of flaming chainsaws you must juggle naked.

From my experience with [Sigstore](https://www.sigstore.dev/) I knew there was a better way. Instead of baking a public key into the device, you could bake in a trust policy, and sign the blob using a short-lived certificate based on a short-lived OIDC token minted from [your CI environment of choice](https://docs.sigstore.dev/quickstart/quickstart-ci/#using-cosign-within-your-ci-system). Sure, there's the problem of updating the trust policy, but that's ~[basically solved](https://theupdateframework.io/)~ another topic for another blog post.

So back in May I put all that together and wrote a [Rust firmware that supports Sigstore-signed OTA updates](https://github.com/imjasonh/esp32). If you tell it to update an image that my CI workflow didn't sign, it will refuse and keep on chugging. If your update is signed correctly, it downloads the new firmware, puts it into its inactive slot, points the bootloader at that slot, and reboots itself.

# Third-Party Notices

This repository is licensed under the Apache License, Version 2.0 (see `LICENSE`).
It incorporates or adapts material from the following sources:

## 1. `ethan-keller/moser-worm-improved-bounds` (Apache-2.0)

`upper-bound-lean/LebesgueCover/Defs.lean` is adapted from `MoserWorm/Common/Area.lean`
and `MoserWorm/Common/Defs.lean` in
`https://github.com/ethan-keller/moser-worm-improved-bounds`
(commit `9a3394130fe4f7b1df6ffdeffda16601795d9ce4`),
Copyright (c) 2026 Ethan Keller, licensed under the Apache License, Version 2.0.
`upper-bound-lean/LebesgueCover/PolygonSound.lean` calls `Defs.lean`'s area lemmas
rather than directly adapting `MoserWorm` source files.

## 2. `c13b-lebesgue-universal-cover-constant` v1 (Apache-2.0)

`Defs.lean`, `ConstantWidth.lean`, `IntervalCore.lean`, `IntervalSound.lean`,
`CertCore.lean`, and `PolygonSound.lean` derive from the prior v1 formalization
(commit `86cb7c25557828c35db700cd15c971946665e537`), Copyright (c) 2026 G. Du,
licensed under the Apache License, Version 2.0. The first four files are unchanged;
`CertCore.lean` and `PolygonSound.lean` update only the rational area-target constants.

## 3. `FireflySentinel/optimization-constants-llm-experiment` (MIT License)

The polygonal odd-count angle-selection lemma (`upper-bound-lean/LebesgueCover/AngleSelect.lean`)
and the slanted-cut / lower-left chord placement structure
(`upper-bound-lean/LebesgueCover/ZeroGammaProof.lean`) are adapted from
`https://github.com/FireflySentinel/optimization-constants-llm-experiment`
(commit `c9a9682a9bdf9cbc73a839953d35ef35eee84a81`, `lebesgue-universal-cover`).
The full MIT License text is reproduced below:

```text
MIT License

Copyright (c) 2026 FireflySentinel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

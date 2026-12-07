# Pin

The Lean development is **this repository at commit `b4bf0c7`** (root directory = the tree). Later commits
add the paper, the supplement and this file, and do not touch the tree:

- `b4bf0c7` — `Snevily/K4.lean`: Proposition 1.4 at k = 4 reduced to one finite statement
- `3478e57` — `Snevily/General.lean`: Lemma 3.2, family (E2), for an arbitrary group
- `41f63e3` — deposit hygiene: build outputs untracked
- `8941255` / `3f74c76` — the house gate/tamper harness, and the author's sources

To reproduce: `git checkout b4bf0c7`, then

- toolchain `leanprover/lean4:v4.25.0` (`lean-toolchain`)
- Mathlib `v4.25.0`, commit `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33` (`lakefile.toml`,
  `lake-manifest.json`)
- `sha256sum Snevily/SnevilySubsquare.lean` = `59ad49cf1a266c1e90cd87fe3678f6e4420f0bf59873924a11f53a692f77b452`
- `sha256sum Snevily/General.lean` = `0bc42b586377b9875181c5f6f94f406e8f45aa8aef91e840941ac3259c55baed`
- `sha256sum Snevily/K4.lean` = `3fc481215f2f20a7f865abc24a4658e6a30bfe3540e08c642b02fa4daf3dca43`
- `lake exe cache get && lake build` → 1114 jobs, exit 0
- `lake env lean Check.lean` → exit 0, fifteen statements, axioms `[propext, Classical.choice,
  Quot.sound]` (`quadrangle` and `quadrat_mul` on `propext` only)

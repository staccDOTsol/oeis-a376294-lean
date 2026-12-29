> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# oeis-a376294-lean

Standalone zero-import Lean `4.37.1` companion formalization for OEIS A376294 (`google-deepmind/formal-conjectures#12862`: `a(n)` is the product of prime power factors `p^e` of `n` with base and exponent concatenated in base 10; is there any fixed point `a(n) = n` with `n > 1`?).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace OeisA376294`)

Zero imports, zero `sorry`, zero `native_decide`, zero `set_option`. Of the 7 headline theorems, `test_a` uses **0 axioms** and the remaining 6 depend strictly on `[propext, Classical.choice, Quot.sound]`:

- `test_a` (**`0` axioms**): `a 1 = 1 /\ a 5 = 51 /\ a 20 = 1122` (matching the FC#12862 test case without `native_decide`).
- `ten_pow_numDigits_le` (std-3): `10^(numDigits e) <= 10 * e` for all `e >= 1`.
- `two_pow_pred_gt_eleven_mul` (std-3): `11 * e < 2^(e - 1)` for all `e >= 10`.
- `concat_lt_pow_of_ge_ten` (std-3): `concat p e < p^e` for all `p >= 2` and all `e >= 10`.
- `no_prime_power_fixed_point` (std-3): for **ALL** primes `p` and **ALL** `e >= 1`, `concat p e != p^e` (no prime power `p^e` is ever a fixed point of `a`).
- `sqfree_lt_sqfreeConcat` (std-3): for any nonempty list of positive bases, `prod p < prod (concat p 1)` (excluding all squarefree `n > 1`).
- `no_fixed_point_2_to_50` (std-3): kernel-verified check that `a n != n` for all `2 <= n <= 50`.

Notes on docstrings: header line 25 mentions `no_squarefree_fixed_point` whereas the proved theorem is `sqfree_lt_sqfreeConcat`; line 266 describes `no_fixed_point_2_to_50` as `0 axioms`, whereas it uses `[propext, Classical.choice, Quot.sound]` (only `test_a` uses `0` axioms). Lines 292-298 contain trailing `#print axioms` statements. The `.lean` file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `OEISA376294.lean` (`300` lines, `11,575` bytes, SHA256 `0f5f5076cb8d4d01499dcbced0aab15c489fe8f5cd67343d38fbcf23e3c816bd`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA376294.lean
shasum -a 256 -c SHA256SUMS.txt
```

The general question (whether any composite non-squarefree `n > 1` satisfies `a n = n`) remains open.

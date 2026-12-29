# Changelog

## 2026-12-29

- Initial public release of `OEISA376294.lean` (standalone zero-import Lean `4.37.1` companion formalization for OEIS A376294 / `google-deepmind/formal-conjectures#12862`).
- Verified 7 headline theorems (`test_a` with 0 axioms, 6 strictly `[propext, Classical.choice, Quot.sound]`), including `no_prime_power_fixed_point` (all primes `p`, all `e >= 1`), `sqfree_lt_sqfreeConcat`, and `no_fixed_point_2_to_50`.
- Documented two benign docstring notes (`L25` name `sqfree_lt_sqfreeConcat`, `L266` std-3 axioms on `no_fixed_point_2_to_50`) while preserving the audited `.lean` file byte-for-byte.
- Added MIT `LICENSE`, `.github/FUNDING.yml`, `README.md`, and `SHA256SUMS.txt`.

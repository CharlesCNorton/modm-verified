# MOD-m Verified: Parametric Proof for All Moduli

General Coq proof that the weight pattern `(1, 1, ..., 1, 1-m)` computes Hamming weight mod m for ANY modulus m ≥ 2.

## The Theorem

```coq
Theorem cumsum_eq_mod (m : Z) (k : nat) :
  m >= 2 ->
  cumsum m k = (Z.of_nat k) mod m.
```

This single theorem subsumes all specific cases: MOD-2, MOD-3, MOD-5, MOD-7, and beyond.

## The Construction

For modulus m, use weights where position i gets:
- `1` if `i mod m ≠ 0`
- `1-m` if `i mod m = 0`

The cumulative sum resets to 0 every m steps because `1 + 1 + ... + 1 + (1-m) = 0`.

## Proof Structure

1. **weight_step**: Shows that adding `weight_at(k+1)` to `k mod m` yields `(k+1) mod m`
2. **cumsum_eq_mod**: Induction using weight_step

Both lemmas are axiom-free ("Closed under the global context").

## The MOD-m Family

| Repo | Function | Specific Proof | Weights |
|------|----------|----------------|---------|
| [threshold-logic-verified](https://github.com/CharlesCNorton/threshold-logic-verified) | MOD-2 | Yes | [tiny-parity-prover](https://huggingface.co/phanerozoic/tiny-parity-prover) |
| [mod3-verified](https://github.com/CharlesCNorton/mod3-verified) | MOD-3 | Yes | [tiny-mod3-prover](https://huggingface.co/phanerozoic/tiny-mod3-prover) |
| [mod5-verified](https://github.com/CharlesCNorton/mod5-verified) | MOD-5 | Yes | [tiny-mod5-prover](https://huggingface.co/phanerozoic/tiny-mod5-prover) |
| [mod7-verified](https://github.com/CharlesCNorton/mod7-verified) | MOD-7 | Yes | [tiny-mod7-prover](https://huggingface.co/phanerozoic/tiny-mod7-prover) |
| **modm-verified** | MOD-m | **General** | — |

## License

MIT

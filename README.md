# Finite-Index Subgroups of Transcendental Galois Groups (MathOverflow 503569)

Unconditional, formally verified Lean 4 resolution of
[MathOverflow question 503569](https://mathoverflow.net/questions/503569) (*"Finite index subgroups
of transcendental Galois groups"*, November 2025), together with a standalone AMS LaTeX paper.

## Main Results

Let $K / k$ be a transcendental extension of algebraically closed fields and
$G = \operatorname{Aut}(K / k) = (K \simeq_{\mathrm{a}}[k] K)$. MathOverflow 503569 asks whether $G$
possesses any proper subgroup of finite index, with particular emphasis on $\operatorname{char}(k) > 0$.
We construct the *relative inseparable-degree index*
$$\nu(\sigma) = v_p\bigl([F_0 F_\sigma : F_0]_i\bigr) - v_p\bigl([F_0 F_\sigma : F_\sigma]_i\bigr) \in \mathbb{Z}$$
for any finitely generated subextension $F_0 = k(S)$ with $K / F_0$ algebraic, and prove:

1. **`Mathoverflow503569.exists_surjective_hom_to_int`**: For every prime $p$, every field $k$ of
   characteristic $p$ (in particular $k = \overline{\mathbb{F}_p}$ or any algebraically closed field
   of characteristic $p$), and $K = \overline{k(t)} = \operatorname{AlgebraicClosure}(\operatorname{RatFunc} k)$,
   there exists a surjective group homomorphism $(K \simeq_{\mathrm{a}}[k] K) \to^* \operatorname{Multiplicative} \mathbb{Z}$
   (since any lift $\sigma_0 \in \operatorname{Aut}(K / k)$ of $t \mapsto t^p$ satisfies $\nu(\sigma_0) = -1$).
2. **`Mathoverflow503569.exists_normal_subgroup_of_index`** and
   **`Mathoverflow503569.exists_proper_finiteIndex_normal_subgroup`**: For every $n \ge 1$,
   $\operatorname{Aut}(K / k)$ has a normal subgroup of exact finite index $n$ (proper for all $n \ge 2$).
3. **`Mathoverflow503569.mathoverflow_503569`**: Universe-polymorphic (`universe u v`) resolution of
   MathOverflow 503569.

*Scope note.* This resolves the question in the affirmative for finite positive transcendence degree
in prime characteristic; the distinct infinite-transcendence-degree variant over $\overline{\mathbb{F}_p}$
(noted in a follow-up comment on MathOverflow 503569, cf. Lascar 1992, 1997) remains open and is
discussed in `paper/mathoverflow_503569.tex`.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom
axioms, `0` `decide`/`native_decide`, `0` `maxHeartbeats` overrides).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (62 lines, Mathlib imports only).
- `Solution.lean` — re-exports `Mathoverflow503569` for mechanical verification by `lake comparator`.
- `Mathoverflow503569.lean` — complete self-contained Lean 4 proof (1,034 lines).
- `paper/mathoverflow_503569.tex`, `paper/mathoverflow_503569.pdf` — standalone 9-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

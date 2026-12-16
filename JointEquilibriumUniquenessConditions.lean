/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointUnique
import PathUniquenessSharp
import IntegratedStability

/-!
# Joint equilibrium uniqueness conditions (Stage 1651)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1651:
`JointEquilibriumUniquenessConditions`. Separate draft; not integrated
into the formal library and not published. Classified BRIDGE by the
overlap audit: contraction/monotonicity uniqueness machinery already
exists, and this file re-proves none of it. It states, in one headline,
the exact conditions under which three existing uniqueness legs hold,
and the exact failure boundary outside one of them. No joint map, no
state type and no equilibrium concept is redefined, and no
identification between the three legs' models is supplied or claimed:
the stationary chosen-labour economy (Stage 977), the no-issuance
heterogeneous-patience path economy (Stage 394) and the abstract
contraction sequence (Stage 1016) share no common tuple in the base,
so uniqueness of a Stage 1647--1650 joint fixed point is not proved
here. That identification is the remaining work, and it is why the
label is PARTIAL.

**Headline.** `joint_uniqueness_conditions` composes, inside its
proof, `JointUnique.unique` (Stage 977: a stationary capital intensity
satisfying the patient holder's Euler condition and a labour total
satisfying the labour fixed point are pinned to the unique stationary
pair), `PathUniquenessSharp.unique_noissuance_sharp` (Stage 394: two
no-issuance equilibria with heterogeneous patience in `[bL, bU]`,
positive returns, and the sharp spread condition
`(γp - 1) * (1 - e) < 1 + e` for `e = sqrt ((bL / bU) ^ N)` coincide
in returns before `N` and in shares up to `N`), and
`IntegratedStability.contract_tendsto` (Stage 1016: a non-negative
sequence contracting by `q < 1` up to a vanishing error tends to
zero). The conditions are sufficient, exactly as in the base; no
necessity is claimed. The two-period heterogeneous band of
`PathUniquenessHetero.unique_two_period_band` is a further sufficient
condition in the same family and is not composed here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stationary parameters `α, A, β, δ, φ, Lw` and candidate pair `k, L` with Euler and labour fixed-point equations | Supplied (Stage 977 hypotheses) |
| Path parameters `σ, c, γp, bL, bU`, patience `b`, initial shares `x0`, horizon `N`, both equilibria `x, Q` and `x', Q'`, positive returns, sharp spread condition | Supplied (Stage 394 hypotheses); issuance is fixed at `g = 0` there, so issuance with heterogeneous patience remains open in the base |
| Contraction data `v, d, q` with `0 ≤ q < 1`, vanishing error and one-step bound | Supplied (Stage 1016 hypotheses) |
| `k` and `L` pinned to the unique stationary pair | Derived (Stage 977 `JointUnique.unique`) |
| Return paths equal before `N`, share paths equal up to `N` | Derived (Stage 394 `unique_noissuance_sharp`) |
| `v` tends to zero | Derived (Stage 1016 `contract_tendsto`) |
| Identification of the three models at one joint tuple; uniqueness of the Stage 1647--1650 joint equilibrium; necessity of any condition; uniqueness under issuance with heterogeneous patience | Not claimed; Stages 1647--1656 and open in the base |

**NEGATIVE.** `equal_fractions_full_sale_not_unique_NEGATIVE`: at full
sale (`lam = 1`) with equal saving fractions, every simplex split is
a fixed point of the share step (Stage 1016
`IntegratedStability.lambda_one_continuum`), so two distinct splits
are both stationary and uniqueness fails exactly outside the
`lam < 1` / distinct-fraction regime. The headline's conditions
cannot be dropped in that direction.

**Non-vacuity.** `witness_concrete` exhibits two distinct simplex
splits on `Fin 2`, the equal split and the concentrated split, both
fixed by the full-sale equal-fraction step, so the NEGATIVE regime is
inhabited with numbers.

**Status: PARTIAL (BRIDGE).** The three sufficient-condition legs and
the failure boundary are proved as stated from the named base
theorems. This is not a uniqueness theorem for one joint equilibrium
tuple, because the base contains no identification of the three
models, and none is invented here.
-/

namespace JointEquilibriumUniquenessConditions

/-- **Headline (BRIDGE).** Uniqueness holds leg by leg under the exact
base conditions: the stationary chosen-labour pair is pinned
(Stage 977), two no-issuance heterogeneous-patience equilibria
coincide under the sharp spread condition (Stage 394), and a
sequence contracting by `q < 1` up to vanishing error tends to zero
(Stage 1016). No common tuple across the three legs is claimed. -/
theorem joint_uniqueness_conditions {H : Type*} [Fintype H] [Nonempty H]
    (α A β δ φ Lw k L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (hk : 0 < k)
    (hR : β * DepreciationGolden.rgross α A δ k = 1)
    (hL : L = Lw + LabourChoice.lstar (WageGrant.wage α A k)
      ((DepreciationGolden.rgross α A δ k - 1) * k * L) φ)
    (σ c γp bL bU : ℝ) (b x0 : H → ℝ) (hγp : 1 < γp) (hbL : 0 < bL)
    (hbLU : bL ≤ bU) (hb : ∀ h, bL ≤ b h ∧ b h ≤ bU)
    (hx0 : ∀ h, 0 ≤ x0 h) (N : ℕ)
    (hspread : (γp - 1) * (1 - Real.sqrt ((bL / bU) ^ N))
      < 1 + Real.sqrt ((bL / bU) ^ N))
    (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ)
    (he : PathUniquenessNoIssuance.IsEqN 0 σ c γp b x0 N x Q)
    (he' : PathUniquenessNoIssuance.IsEqN 0 σ c γp b x0 N x' Q')
    (hQ : ∀ t < N, 0 < Q t) (hQ' : ∀ t < N, 0 < Q' t)
    (v d : ℕ → ℝ) (q : ℝ) (hv : ∀ n, 0 ≤ v n) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hd : Filter.Tendsto d Filter.atTop (nhds 0))
    (hstep : ∀ n, v (n + 1) ≤ q * v n + d n) :
    (k = DepreciationGolden.kstar_d α A β δ ∧
      L = HolderFixedPoint.Lstar
        (WageGrant.wage α A (DepreciationGolden.kstar_d α A β δ))
        ((DepreciationGolden.rgross α A δ
          (DepreciationGolden.kstar_d α A β δ) - 1)
          * DepreciationGolden.kstar_d α A β δ) φ Lw) ∧
    ((∀ t < N, Q t = Q' t) ∧ ∀ t ≤ N, x t = x' t) ∧
    Filter.Tendsto v Filter.atTop (nhds 0) :=
  ⟨JointUnique.unique α A β δ φ Lw k L hα hα1 hA hβ hβ1 hδ0 hφ hk
      hR hL,
    PathUniquenessSharp.unique_noissuance_sharp σ c γp bL bU b x0 hγp
      hbL hbLU hb hx0 N hspread x x' Q Q' he he' hQ hQ',
    IntegratedStability.contract_tendsto v d q hv hq0 hq1 hd hstep⟩

/-- **NEGATIVE.** At full sale with equal saving fractions every
simplex split is stationary (Stage 1016 `lambda_one_continuum`), so
distinct splits give distinct stationary share distributions:
uniqueness fails outside the `lam < 1` / distinct-fraction regime. -/
theorem equal_fractions_full_sale_not_unique_NEGATIVE {I : Type*}
    [Fintype I] (γ' c : ℝ) (hγ' : 0 ≤ γ') (hc : 0 < c)
    (y z : I → ℝ) (hy : VotedOwnership.Simplex y)
    (hz : VotedOwnership.Simplex z) (hyz : y ≠ z) :
    ConstrainedShares.stepK γ' 1 (fun _ => c) y = y ∧
    ConstrainedShares.stepK γ' 1 (fun _ => c) z = z ∧ y ≠ z :=
  ⟨IntegratedStability.lambda_one_continuum γ' c hγ' hc y hy,
    IntegratedStability.lambda_one_continuum γ' c hγ' hc z hz, hyz⟩

/-- **Non-vacuity witness.** On `Fin 2` the equal split and the
concentrated split are distinct simplex points, both fixed by the
full-sale equal-fraction step at fraction `1 / 2`. -/
theorem witness_concrete :
    ∃ y z : Fin 2 → ℝ, VotedOwnership.Simplex y ∧
      VotedOwnership.Simplex z ∧ y ≠ z ∧
      ConstrainedShares.stepK 0 1 (fun _ => (1 : ℝ) / 2) y = y ∧
      ConstrainedShares.stepK 0 1 (fun _ => (1 : ℝ) / 2) z = z := by
  have hy : VotedOwnership.Simplex (fun _ : Fin 2 => (1 : ℝ) / 2) :=
    ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  have hz : VotedOwnership.Simplex
      (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) :=
    ⟨fun i => by by_cases hi : i = 0 <;> simp [hi],
      by rw [Fin.sum_univ_two]; norm_num⟩
  have hne : (fun _ : Fin 2 => (1 : ℝ) / 2)
      ≠ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  obtain ⟨hfixy, hfixz, -⟩ :=
    equal_fractions_full_sale_not_unique_NEGATIVE 0 ((1 : ℝ) / 2)
      le_rfl (by norm_num) _ _ hy hz hne
  exact ⟨_, _, hy, hz, hne, hfixy, hfixz⟩

end JointEquilibriumUniquenessConditions

#print axioms JointEquilibriumUniquenessConditions.joint_uniqueness_conditions
#print axioms JointEquilibriumUniquenessConditions.equal_fractions_full_sale_not_unique_NEGATIVE
#print axioms JointEquilibriumUniquenessConditions.witness_concrete

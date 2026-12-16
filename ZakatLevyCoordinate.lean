/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFiscalAndLevySystem
import LeviesAndInheritance

/-!
# Zakat levy coordinate (Stage 1768)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library, not published, no push. Scope block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` §8/§11: zakat as a derived cash-flow
coordinate in the tuple -- the Lean part only. Whether any contract
or levy so formalised is Shariah-compliant, which assets are
zakatable, the nisab in a given jurisdiction, hawl (holding-period)
rules and eligible recipients are a non-Lean gate (qualified
scholarly/legal review); nothing here mints that validation, and no
compliance claim is made. Composes exact named base theorems
in-proof (`EndogenousFiscalAndLevySystem.progressive_levy_incidence`
at rate `1/40`; `LeviesAndInheritance.levyStep_simplex_floor` and
`levy_funds_grant` at `τ = 1/40`); imports no separate draft.

**Headline.** `zakat_coordinate`: zakat due is the base
exemption-floored levy at rate `1/40` -- zero at or below the nisab
(exemption), exactly `(wealth - nisab) / 40` above it, monotone in
wealth, with post-zakat gaps above the nisab scaled by exactly
`39/40` (incidence on relative wealth, hence on any saving/ownership
share proportional to it). `zakat_share_floor`: as a share
coordinate at `τ = 1/40` the base levy step preserves the ownership
simplex and floors every share at `1 / (40 * card I)`, and the take
funds the equal grant exactly (`zakat_funds_grant`, composing
`levy_funds_grant`). The cash-flow the equilibrium omitted is now a
named coordinate with exact incidence.

**Kill criterion applied.** The rate `1/40`, the nisab, the wealth
base and the recipient rule are supplied normative/institutional
parameters: no equation in the base derives `1/40` from voting,
welfare or equilibrium conditions (base NEGATIVE
`LeviesAndInheritance.levy_not_voted_not_optimal`: distinct rates
satisfy the same simplex/floor conclusions), and identifying the
wealth base with derived ownership wealth in the Stage 1656/1716
joint tuple is not discharged here. Supplied coordinate ⇒ PARTIAL;
the stage stops there. Incidence on derived `s`/`κ` specifically
(rather than on wealth/share gaps) is likewise not claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Rate `1/40`, nisab, wealth base, recipients, hawl/zakatable-asset rules | Supplied (normative/institutional; non-Lean gate for validity) |
| Zero below nisab; `(wealth-nisab)/40` above; monotonicity; `39/40` gap scaling; simplex floor `1/(40·card)`; grant funding identity | Derived in-proof from named base theorems |
| Rate/nisab/base derived in-tuple; incidence on derived `s`/`κ`; Shariah-compliance validation | Not claimed; PARTIAL residual / non-Lean gate |

**NEGATIVE.** `zakat_does_not_equalise_NEGATIVE`: above the nisab a
strict wealth gap survives zakat (scaled, not closed), and wealth at
or below the nisab is untouched -- the levy alone is not an
equalisation theorem.

**Non-vacuity.** `witness_concrete`: nisab `100`, wealth `500` ⇒
due `10`, post-zakat `490`; wealth `80` ⇒ due `0`.

**Status: PARTIAL.** Exact levy coordinate and incidence; supplied
parameters and tuple identification not discharged.
-/

namespace ZakatLevyCoordinate

open EndogenousFiscalAndLevySystem

/-- Zakat due as a cash-flow coordinate: base exemption-floored levy
at rate `1/40`, exemption = nisab. Rate and nisab are supplied
normative parameters, not derived. -/
noncomputable def zakatDue (nisab wealth : ℝ) : ℝ :=
  levyDueOf (1 / 40) nisab wealth

/-- Post-zakat wealth: base post-levy coordinate at rate `1/40`. -/
noncomputable def postZakat (nisab wealth : ℝ) : ℝ :=
  postLevyOf (1 / 40) nisab wealth

/-- The base fiscal system specialised to the zakat rate/nisab, so
base incidence theorems compose at exactly this coordinate. -/
noncomputable def zakatSystem (nisab : ℝ) : FiscalSystem :=
  { witnessSystem with levyRate := 1 / 40, exemption := nisab }

/-- **Headline (coordinate + incidence).** Zero at/below nisab;
`(wealth - nisab)/40` above; monotone; post-zakat gap above nisab
scaled by exactly `39/40`; untouched at/below nisab. All legs
composed from `progressive_levy_incidence` at `zakatSystem`. -/
theorem zakat_coordinate (nisab : ℝ) :
    (∀ wealth : ℝ, wealth ≤ nisab → zakatDue nisab wealth = 0)
    ∧ (∀ wealth : ℝ, nisab ≤ wealth →
        zakatDue nisab wealth = (wealth - nisab) / 40)
    ∧ (∀ wealth₁ wealth₂ : ℝ, wealth₁ ≤ wealth₂ →
        zakatDue nisab wealth₁ ≤ zakatDue nisab wealth₂)
    ∧ (∀ wealth₁ wealth₂ : ℝ, nisab ≤ wealth₁ → nisab ≤ wealth₂ →
        postZakat nisab wealth₁ - postZakat nisab wealth₂
          = (39 / 40) * (wealth₁ - wealth₂))
    ∧ (∀ wealth : ℝ, wealth ≤ nisab →
        postZakat nisab wealth = wealth) := by
  have h := progressive_levy_incidence (zakatSystem nisab)
  change (∀ wealth : ℝ, wealth ≤ nisab →
        levyDueOf (1 / 40) nisab wealth = 0)
      ∧ (∀ wealth : ℝ, nisab ≤ wealth →
        levyDueOf (1 / 40) nisab wealth
          = (1 / 40) * (wealth - nisab))
      ∧ (∀ wealth₁ wealth₂ : ℝ, wealth₁ ≤ wealth₂ →
        0 ≤ (1 / 40 : ℝ) →
        levyDueOf (1 / 40) nisab wealth₁
          ≤ levyDueOf (1 / 40) nisab wealth₂)
      ∧ _ ∧ (∀ wealth : ℝ, wealth ≤ nisab →
        postLevyOf (1 / 40) nisab wealth = wealth) at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro wealth hw
    exact h.1 wealth hw
  · intro wealth hw
    have := h.2.1 wealth hw
    unfold zakatDue
    rw [this]
    ring
  · intro wealth₁ wealth₂ hw
    exact h.2.2.1 wealth₁ wealth₂ hw (by norm_num)
  · intro wealth₁ wealth₂ h₁ h₂
    -- Gap scaling at arbitrary above-nisab wealths, via the
    -- above-nisab formula leg composed above.
    have e₁ : zakatDue nisab wealth₁ = (wealth₁ - nisab) / 40 := by
      have := h.2.1 wealth₁ h₁
      unfold zakatDue
      rw [this]; ring
    have e₂ : zakatDue nisab wealth₂ = (wealth₂ - nisab) / 40 := by
      have := h.2.1 wealth₂ h₂
      unfold zakatDue
      rw [this]; ring
    unfold postZakat postLevyOf
    change wealth₁ - zakatDue nisab wealth₁
        - (wealth₂ - zakatDue nisab wealth₂) = _
    rw [e₁, e₂]
    ring
  · intro wealth hw
    exact h.2.2.2.2 wealth hw

/-- **Share coordinate.** At `τ = 1/40` the base levy step preserves
the ownership simplex and floors every share at `1 / (40 * card I)`.
Composed from `levyStep_simplex_floor`. -/
theorem zakat_share_floor {I : Type*} [Fintype I] [Nonempty I]
    {x : I → ℝ} (hx : VotedOwnership.Simplex x) :
    VotedOwnership.Simplex (LeviesAndInheritance.levyStep (1 / 40) x)
    ∧ ∀ i, 1 / (40 * (Fintype.card I : ℝ))
        ≤ LeviesAndInheritance.levyStep (1 / 40) x i := by
  obtain ⟨hsimp, hfloor⟩ :=
    LeviesAndInheritance.levyStep_simplex_floor
      (I := I) (τ := 1 / 40) (by norm_num) (by norm_num) hx
  refine ⟨hsimp, fun i => ?_⟩
  have := hfloor i
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) :=
    VotedOwnership.card_pos_real
  have heq : (1 / 40 : ℝ) / (Fintype.card I : ℝ)
      = 1 / (40 * (Fintype.card I : ℝ)) := by
    field_simp
  rwa [heq] at this

/-- **Grant funding.** The zakat take on aggregate claims value `V`
funds the equal per-capita grant pool exactly; budget closes inside
the economy. Composed from `levy_funds_grant` at `τ = 1/40`
(hypotheses `0 < γi`, `lam < 1` are that theorem's, retained). -/
theorem zakat_funds_grant {I : Type*} [Fintype I] [Nonempty I]
    {V γi lam : ℝ} {x : I → ℝ} {j : I}
    (hV : 0 < V) (hx : VotedOwnership.Simplex x)
    (hγi : 0 < γi) (hl1 : lam < 1) :
    (∑ _i : I, LeviesAndInheritance.grantPerCapita (I := I)
        (1 / 40) V)
      = LeviesAndInheritance.levyRevenue (1 / 40) V
    ∧ (x j = 0 →
        LeviesAndInheritance.levyStep (1 / 40) x j * V
          = LeviesAndInheritance.grantPerCapita (I := I) (1 / 40) V) := by
  have h := LeviesAndInheritance.levy_funds_grant
    (I := I) (τ := 1 / 40) (V := V) (γi := γi) (lam := lam)
    (x := x) (j := j) (by norm_num) (by norm_num) hV hx hγi hl1
  exact ⟨h.1, h.2.2.2.1⟩

/-- **NEGATIVE.** Zakat alone does not equalise: a strict gap above
the nisab survives (scaled by `39/40`, not closed), and sub-nisab
wealth is untouched, so gaps straddling the nisab persist too. -/
theorem zakat_does_not_equalise_NEGATIVE (nisab : ℝ)
    {wealth₁ wealth₂ : ℝ} (h₁ : nisab ≤ wealth₂)
    (hgap : wealth₂ < wealth₁) :
    postZakat nisab wealth₂ < postZakat nisab wealth₁
    ∧ ∀ wealth : ℝ, wealth ≤ nisab → zakatDue nisab wealth = 0 := by
  have hcoord := zakat_coordinate nisab
  constructor
  · have hgap' := hcoord.2.2.2.1 wealth₁ wealth₂
      (le_trans h₁ hgap.le) h₁
    have : (0 : ℝ) < (39 / 40) * (wealth₁ - wealth₂) := by
      apply mul_pos (by norm_num)
      linarith
    linarith
  · exact hcoord.1

/-- **Non-vacuity witness.** Nisab `100`: wealth `500` pays `10`,
keeps `490`; wealth `80` pays `0`. -/
theorem witness_concrete :
    zakatDue 100 500 = 10 ∧ postZakat 100 500 = 490
      ∧ zakatDue 100 80 = 0 ∧ postZakat 100 80 = 80 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [zakatDue, postZakat, levyDueOf, postLevyOf]

end ZakatLevyCoordinate

#print axioms ZakatLevyCoordinate.zakat_coordinate
#print axioms ZakatLevyCoordinate.zakat_share_floor
#print axioms ZakatLevyCoordinate.zakat_funds_grant
#print axioms ZakatLevyCoordinate.zakat_does_not_equalise_NEGATIVE
#print axioms ZakatLevyCoordinate.witness_concrete

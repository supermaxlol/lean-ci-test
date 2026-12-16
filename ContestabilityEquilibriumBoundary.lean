/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Entrenchment

/-!
# Contestability equilibrium boundary (Stage 1659)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1659: `ContestabilityEquilibriumBoundary`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: the contestability/capture boundary is
transported to the joint equilibrium, not re-derived. Drafts 1477,
1510 and 1584 are names only and are not composed. The proved leg is
Stage 1289 `Entrenchment.entrenchment_headline`, with the capture
NEGATIVE cited from Stage 1289
`Entrenchment.no_floor_fixed_quota_fails`. No governance, share,
quota or equilibrium object is redefined here.

**Headline.** `contestability_equilibrium_boundary` composes, inside
its proof, `Entrenchment.entrenchment_headline` at a maintained share
floor `f` and a fixed quota `q` in `[1 - f, 1)`: every successor path
whose adoptions are carried by a decisive coalition strictly
preferring the successor is eventually constant, the whole electorate
is decisive at every date (a unanimous challenger can still amend:
contestability is not paralysis), no coalition missing one holder is
ever decisive, and -- the one coordinate read off here beyond
Stage 1289 -- no singleton holder is ever decisive, since a singleton
is contained in the complement of any other holder and decisiveness
is monotone (`VotingPower.decisive_mono`). Capture by one holder and
capture by all-but-one are both excluded exactly inside the
floor-plus-quota interval, while unanimous amendment remains open.
That interval is the contestability boundary of the joint
equilibrium: reproductive stability is claimed only inside it.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Constitution/menu type `G`, holder type `I`, payoff `pay` | Supplied |
| Share path `x`, simplex condition `hsum` at every date | Supplied |
| Floor `f` and its maintenance `hf` at every date | Supplied hypothesis (Stage 1285/1286 interface in Stage 1289); not derived from saving, issuance or ownership dynamics here |
| Quota `q` with `1 - f ≤ q` and `q < 1` | Supplied |
| Successor path `c`, finite range `hfin`, decisive-adoption step condition `hstep` | Supplied |
| Absorption `Entrenchment.Absorbing c` | Derived (Stage 1289 `entrenchment_headline`) |
| Non-paralysis at every date, `Entrenchment.NonParalysing (x t) q` | Derived (Stage 1289 `entrenchment_headline`) |
| No all-but-one coalition decisive at any date | Derived (Stage 1289 `entrenchment_headline`) |
| No singleton holder decisive at any date | Derived here from the previous line by `VotingPower.decisive_mono` |
| Maintenance of the floor by the joint equilibrium itself; derivation of shares from `s`, household fractions or non-labour incomes; viability, welfare or clearing from governance stability | Not claimed; Stages 1630, 1636, 1656, 1657 |

**NEGATIVE.** `capture_without_floor_NEGATIVE` is Stage 1289
`no_floor_fixed_quota_fails` transported unchanged: without a
maintained floor, at every quota in `[0, 1)` there are simplex shares
at which a singleton holder is already decisive and the other holder
sits below the floor the quota interval would need. Fixed-quota
contestability without the floor is capture waiting for
concentration; the floor hypothesis in the headline is doing real
work and cannot be dropped.

**Non-vacuity.** `witness_concrete` reuses Stage 1289
`entrenchment_witness`: three equal holders at shares `1 / 3`, floor
`1 / 3` maintained, quota `3 / 4` in `[2 / 3, 1)`, non-paralysis
holding and the constant successor path absorbing, so the headline
hypotheses are inhabited at concrete coordinates.

**Status: PARTIAL (BRIDGE).** The boundary identification is proved
as stated from the named Stage 1289 theorems. This is not a new
contestability theorem, not a proof that the joint equilibrium
maintains the share floor, and not the joint fixed point: floor
maintenance, share derivation and clearing remain supplied or
later-stage objects exactly as tabled above.
-/

namespace ContestabilityEquilibriumBoundary

/-- **Headline (BRIDGE).** Inside the floor-plus-quota interval
`f ≤ x t i` at every date and `1 - f ≤ q < 1`, the Stage 1289
boundary reads at the joint equilibrium as: absorption of every
decisively adopted successor path, non-paralysis (the whole
electorate decisive, so a unanimous challenger can still amend) at
every date, no all-but-one coalition decisive, and no singleton
holder decisive. Contestability is preserved without capture
exactly inside this interval. -/
theorem contestability_equilibrium_boundary {G I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
    (pay : G → I → ℝ) (x : ℕ → I → ℝ)
    (hsum : ∀ t : ℕ, ∑ i, x t i = 1)
    (f q : ℝ) (hf : ∀ t : ℕ, ∀ i : I, f ≤ x t i)
    (hqlo : 1 - f ≤ q) (hqhi : q < 1)
    (c : ℕ → G) (hfin : (Set.range c).Finite)
    (hstep : ∀ t : ℕ, c (t + 1) = c t ∨
      ∃ S : Finset I, VotingPower.Decisive (x t) q S ∧
        ∀ i ∈ S, pay (c t) i < pay (c (t + 1)) i) :
    Entrenchment.Absorbing c ∧
      (∀ t : ℕ, Entrenchment.NonParalysing (x t) q) ∧
      (∀ t : ℕ, ∀ i : I,
        ¬ VotingPower.Decisive (x t) q (Finset.univ \ {i})) ∧
      (∀ t : ℕ, ∀ i : I,
        ¬ VotingPower.Decisive (x t) q {i}) := by
  obtain ⟨habs, hnonpar, hcompl⟩ :=
    Entrenchment.entrenchment_headline pay x hsum f q hf hqlo hqhi
      c hfin hstep
  have hxnn : ∀ t : ℕ, ∀ i : I, 0 ≤ x t i :=
    fun t i => le_trans (by linarith) (hf t i)
  refine ⟨habs, hnonpar, hcompl, fun t i hdec => ?_⟩
  obtain ⟨j, hji⟩ := exists_ne i
  exact hcompl t j
    (VotingPower.decisive_mono (hxnn t)
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun hij => hji (Finset.mem_singleton.mp hij).symm⟩))
      hdec)

/-- **NEGATIVE (capture without a floor).** Stage 1289
`no_floor_fixed_quota_fails`, transported unchanged: at every quota
in `[0, 1)` there are two-holder simplex shares at which a singleton
is already decisive and the other holder sits below `(1 - q) / 2`,
under any floor the quota interval would need. -/
theorem capture_without_floor_NEGATIVE :
    ∀ q : ℝ, 0 ≤ q → q < 1 →
      ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        VotingPower.Decisive x q {0} ∧
        x 1 < (1 - q) / 2 :=
  Entrenchment.no_floor_fixed_quota_fails

/-- **Non-vacuity witness.** Stage 1289 `entrenchment_witness` at
three equal holders: floor `1 / 3` met by the equal shares, shares
summing to one, non-paralysis at quota `3 / 4`, and the constant
successor path absorbing. -/
theorem witness_concrete :
    (∀ i : Fin 3, (1 : ℝ) / 3 ≤ AmendmentCycles.cycleShares i) ∧
    (∑ i, AmendmentCycles.cycleShares i = 1) ∧
    Entrenchment.NonParalysing AmendmentCycles.cycleShares (3 / 4) ∧
    Entrenchment.Absorbing (fun _ : ℕ => AmendmentCycles.cycleA) := by
  obtain ⟨hfloor, hsum, -, hnonpar, -, habs, -⟩ :=
    Entrenchment.entrenchment_witness
  exact ⟨hfloor, hsum, hnonpar, habs⟩

end ContestabilityEquilibriumBoundary

#print axioms ContestabilityEquilibriumBoundary.contestability_equilibrium_boundary
#print axioms ContestabilityEquilibriumBoundary.capture_without_floor_NEGATIVE
#print axioms ContestabilityEquilibriumBoundary.witness_concrete

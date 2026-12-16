/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ComputeOperatorEntryExit

/-!
# Entry/exit, joint (Stage 1719)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666.
This file composes named published base theorems in-proof; it
redefines no equilibrium predicate and imports no separate draft.

**Kill criterion applied.** General heterogeneous entry/exit
existence, a firm-mass law, and exit/salvage feeding
ownership/issuance in the Stage 1656 tuple are not in the base;
asserting them would require new supplied fields (entry cost,
salvage and capacity menu are already supplied in the base
`EntryEq`, and a mass/ownership successor would be a further one).
Per the kill criterion those fields are not introduced and no
unidentified tuples are conjoined: the headline characterises one
supplied `EntryEq` tuple, and the label is PARTIAL.

**Headline.** `entry_exit_joint_PARTIAL`: in one active-set
equilibrium, inactive operators dispatch zero, active rents cover
amortised salvage, inactive post-entry rents do not exceed
amortised entry cost at any post-entry clearing price, and a
marginal active operator (`p = c j`) forces `S j ≤ 0`. Composes
the base `EntryEq.inactive_zero` field with
`ComputeOperatorEntryExit.zero_profit_boundary`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Costs `c`, capacities `cap`, entry `F`, salvage `S`, input shares `a`, endowment `X`, spending `M`, horizon `T`, active set `A`, price `p`, quantity `D`, dispatch `x`, and the `EntryEq` hypothesis itself | Supplied (base structure fields) |
| Inactive-zero, salvage cover, no-entry rent bound, marginal-active salvage sign | Derived in-proof from `zero_profit_boundary` and the `EntryEq` fields |
| Existence of `EntryEq` for general heterogeneous operators; free-entry zero-profit price formation; firm-mass dynamics; salvage feeding ownership/issuance; identification with the Stage 1656 tuple | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** The active set is not pinned: identical operators
with costless entry allow two different active sets as equilibria
at the same price and aggregate quantity (base
`active_set_not_pinned`).

**Non-vacuity.** Identical-operator equilibrium exists by explicit
witness (base `exists_entry_eq_identical`).

**Status: PARTIAL (COMPOSE). Entry/exit boundary at one supplied
tuple characterised; general existence and in-tuple salvage
feedback not claimed.**
-/

namespace EntryExitJoint

open ComputeOperatorEntryExit

/-- **Headline (COMPOSE, PARTIAL).** Boundary characterisation of
one active-set equilibrium: inactive dispatch zero, active rents
cover amortised salvage, no profitable entry, marginal active
forces nonpositive salvage. -/
theorem entry_exit_joint_PARTIAL {J ι : Type*} [Fintype J]
    [Fintype ι] [DecidableEq J]
    {c cap F S : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ} {M : ℝ}
    {T : ℕ} {A : Finset J} {p D : ℝ} {x : J → ℝ}
    (hE : EntryEq c cap F S a X M T A p D x) (hT : 0 < T) :
    (∀ j ∉ A, x j = 0) ∧
    (∀ j ∈ A, S j / T ≤ rent c p x j) ∧
    (∀ j ∉ A, ∀ p' x',
      DynamicOperatorMarketClearing.ClearsAt c
          (fun i => if i ∈ insert j A then cap i else 0) a X M p' D x' →
        rent c p' x' j ≤ F j / T) ∧
    (∀ j ∈ A, p = c j → S j ≤ 0) := by
  obtain ⟨hcover, hnoentry, hmarginal⟩ := zero_profit_boundary hE hT
  exact ⟨hE.inactive_zero, hcover, hnoentry, hmarginal⟩

/-- **NEGATIVE.** Two distinct active sets are both equilibria at
the same price and aggregate quantity: entry pins the rent band,
not who is active. -/
theorem active_set_not_pinned_NEGATIVE :
    ∃ A A' : Finset (Fin 2), A ≠ A' ∧
      (∃ x : Fin 2 → ℝ,
        EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x) ∧
      (∃ x : Fin 2 → ℝ,
        EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) 1 1 A' 1 1 x) :=
  active_set_not_pinned

/-- **Non-vacuity witness.** Identical-operator active-set
equilibrium exists. -/
theorem witness_concrete :
    ∃ A : Finset (Fin 2), ∃ x : Fin 2 → ℝ,
      EntryEq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ))
        (fun _ : Fin 1 => (0 : ℝ)) 1 1 A 1 1 x :=
  exists_entry_eq_identical

end EntryExitJoint

#print axioms EntryExitJoint.entry_exit_joint_PARTIAL
#print axioms EntryExitJoint.active_set_not_pinned_NEGATIVE
#print axioms EntryExitJoint.witness_concrete

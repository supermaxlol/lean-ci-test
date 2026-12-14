import EndogenousCycle
import CycleLifecycle

/-! Stage 649 (draft): the wind-down branch of stage 538 embedded in the equilibrium economy.

Stages 538 and 543 left OPEN "the wind-down branch needs project failure in stage 524". Stage 524 is built on the
stage-491 economy (`EndogenousCycle.Economy`, via `eco P`), whose payoffs only need `0 ≤ R s j`, so individual
project failure is already allowed. What was missing is the link between the wind-down ACCOUNTS (stage 538 `wind`:
claims first, then owners pro rata) and the equilibrium PAYOFFS. That link is made here.

A project `j` in state `s` either succeeds with per-unit payoff `ρ s j ≥ 0` or fails with per-unit salvage `a s j`
and per-unit outside claims `c s j : I → ℝ≥0` (suppliers, workers). Set

  `R s j = ρ s j` (success),  `R s j = max(0, a s j − ∑_i c s j i)` (failure).

(i)   `rest_scale`: wind-down scales: at capacity `X`, owners receive `X · max(0, a − C c)`.
(ii)  `wind_delivers`: winding down a failed project with salvage `X a` and claims `X c`, owners by holding shares
      `u h j / X`, credits household `h` with exactly `R s j · u h j`; claimants receive `min(X a, X C c)`; total
      kept and balances nonnegative (538's `wind_total`, `wind_ok`). If salvage is below claims, owners get nothing,
      matching `R s j = 0` (`owners_last`).
(iii) `settle_delivers`: the success branch credits exactly `ρ s j · u h j` (stage 530 settle).
(iv)  `branch_delivers`: in every state and for every project, the branch that occurs (settle or wind) credits each
      household `R s j · u h j`; summed over projects this is the payoff `W R (u h) s` in stage 491's (hence 524's)
      income: `income_from_branches`.
(v)   `withFailure`, `failure_step_exists`, `failure_path`: the economy with these payoffs satisfies every hypothesis
      of stage 491 provided some project pays in every state (`hcov`) and each project pays somewhere (`hpay`);
      so equilibria exist, prices are positive, and the savings path exists and is unique, WITH failure priced in.

So failure and wind-down are priced inside the equilibrium economy: households buy, knowing each project's failure
states and its salvage net of claims. Remaining exclusion: JOINT failure of every project in some state (`hcov`),
which is priced with cash in stages 595–600 (600 `StorageCycle` drops `hcov` for the base cycle).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace WindDownEmbed
open Lifecycle Restructuring CycleLifecycle EndogenousCycle OverlapUniqueness

variable {I : Type*} [Fintype I]

/-- Owners' per-unit payoff of a wound-down project. -/
def windR (a : ℝ) (c : I → ℝ) : ℝ := rest a c

lemma windR_nonneg (a : ℝ) (c : I → ℝ) : 0 ≤ windR a c := le_max_left _ _

lemma C_scale (X : ℝ) (c : I → ℝ) : C (fun i => X * c i) = X * C c := by
  unfold C; rw [Finset.mul_sum]

/-- (i) Wind-down scales with capacity. -/
lemma rest_scale {X : ℝ} (hX : 0 ≤ X) (a : ℝ) (c : I → ℝ) :
    rest (X * a) (fun i => X * c i) = X * rest a c := by
  unfold rest
  rw [C_scale, ← mul_sub]
  calc max 0 (X * (a - C c)) = max (X * 0) (X * (a - C c)) := by rw [mul_zero]
    _ = X * max 0 (a - C c) := (mul_max_of_nonneg _ _ hX).symm

variable {H : Type*} [Fintype H]

/-- Holding shares in one project. -/
def hold (v : H → ℝ) (h : H) : ℝ := v h / ∑ k, v k

lemma hold_sum {v : H → ℝ} (hv : 0 < ∑ k, v k) : ∑ h, hold v h = 1 := by
  unfold hold; rw [← Finset.sum_div, div_self hv.ne']

lemma hold_nonneg {v : H → ℝ} (hv : ∀ h, 0 ≤ v h) (h : H) : 0 ≤ hold v h :=
  div_nonneg (hv h) (Finset.sum_nonneg fun k _ => hv k)

/-- (ii) The wind-down credits each holder exactly its holding times the per-unit owners' payoff. -/
theorem wind_delivers {v : H → ℝ} (hv : 0 < ∑ k, v k) (a : ℝ) (c : I → ℝ) (st : St H)
    (hf : st.f = (∑ k, v k) * a) (h : H) :
    (wind (fun i => (∑ k, v k) * c i) (hold v) st).h h = st.h h + v h * windR a c := by
  simp only [wind, own, hf, rest_scale hv.le, windR, hold]
  field_simp

/-- (ii) Claimants are paid first: the expense bucket receives `min(X a, X C c)`. -/
theorem wind_claims {v : H → ℝ} (hv : 0 < ∑ k, v k) {a : ℝ} (ha : 0 ≤ a) {c : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (st : St H) (hf : st.f = (∑ k, v k) * a) :
    (wind (fun i => (∑ k, v k) * c i) (hold v) st).x
      = st.x + min ((∑ k, v k) * a) ((∑ k, v k) * C c) := by
  simp only [wind, hf]
  rw [paid_claims (mul_nonneg hv.le ha) (fun i => mul_nonneg hv.le (hc i)), C_scale]

/-- (ii) Accounts: total kept, balances nonnegative. -/
theorem wind_accounts {v : H → ℝ} (hv : 0 < ∑ k, v k) (hv0 : ∀ h, 0 ≤ v h) {c : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) {st : St H} (hs : Ok st) :
    total (wind (fun i => (∑ k, v k) * c i) (hold v) st) = total st ∧
      Ok (wind (fun i => (∑ k, v k) * c i) (hold v) st) :=
  ⟨wind_total (fun i => mul_nonneg hv.le (hc i)) (hold_sum hv) hs.2.2.1,
    wind_ok (fun i => mul_nonneg hv.le (hc i)) (hold_nonneg hv0) hs⟩

/-- (iii) The success branch credits each holder exactly its holding times the per-unit payoff. -/
theorem settle_delivers {v : H → ℝ} (hv : 0 < ∑ k, v k) (ρ : ℝ) (st : St H) (h : H) :
    (settle (hold v) ((∑ k, v k) * ρ - st.f) st).h h = st.h h + v h * ρ := by
  simp only [settle, hold, add_sub_cancel]
  field_simp

/-! ### Branch payoffs in the economy. -/

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Per-unit payoffs with failure: success `ρ`, failure (`F s j`) wound down with salvage `a` and claims `c`. -/
def Rf (F : Sx → J → Prop) (ρ a : Sx → J → ℝ) (c : Sx → J → I → ℝ) (s : Sx) (j : J) : ℝ :=
  if F s j then windR (a s j) (c s j) else ρ s j

omit [Fintype Sx] [Fintype J] in
lemma Rf_nonneg {F : Sx → J → Prop} {ρ a : Sx → J → ℝ} (hρ : ∀ s j, 0 ≤ ρ s j) (c : Sx → J → I → ℝ)
    (s : Sx) (j : J) : 0 ≤ Rf F ρ a c s j := by
  unfold Rf; split_ifs
  · exact windR_nonneg _ _
  · exact hρ s j

/-- The branch that occurs for project `j` in state `s`: settle on success, wind on failure. -/
def branch (F : Sx → J → Prop) (ρ _a : Sx → J → ℝ) (c : Sx → J → I → ℝ) (v : H → ℝ) (s : Sx) (j : J)
    (st : St H) : St H :=
  if F s j then wind (fun i => (∑ k, v k) * c s j i) (hold v) st
  else settle (hold v) ((∑ k, v k) * ρ s j - st.f) st

omit [Fintype Sx] [Fintype J] in
/-- (iv) Whichever branch occurs, each holder is credited exactly `R s j · v h`. -/
theorem branch_delivers {F : Sx → J → Prop} {ρ a : Sx → J → ℝ} {c : Sx → J → I → ℝ} {v : H → ℝ}
    (hv : 0 < ∑ k, v k) (s : Sx) (j : J) (st : St H) (hf : F s j → st.f = (∑ k, v k) * a s j)
    (h : H) : (branch F ρ a c v s j st).h h = st.h h + Rf F ρ a c s j * v h := by
  unfold branch Rf
  split_ifs with hF
  · rw [wind_delivers hv _ _ st (hf hF), mul_comm]
  · rw [settle_delivers hv, mul_comm]

/-- (iv) Summed over projects, the branch credits are the payoff `W` in the stage-491 income. -/
theorem income_from_branches (E : Economy Sx J H) {F : Sx → J → Prop} {ρ a : Sx → J → ℝ}
    {c : Sx → J → I → ℝ} (hR : E.R = Rf F ρ a c) (q : J → ℝ) (u : H → J → ℝ) (s : Sx) (h : H) :
    income E q u s h = ∑ j, Rf F ρ a c s j * u h j + E.ς h * surplus E q u := by
  unfold income W; rw [hR]

/-- (v) The stage-491 economy with failure payoffs. -/
def withFailure (E : Economy Sx J H) (F : Sx → J → Prop) (ρ a : Sx → J → ℝ) (c : Sx → J → I → ℝ)
    (hρ : ∀ s j, 0 ≤ ρ s j) (hcov : ∀ s, ∃ j, 0 < Rf F ρ a c s j)
    (hpay : ∀ j, ∃ s, 0 < Rf F ρ a c s j) : Economy Sx J H :=
  { E with R := Rf F ρ a c, hR := Rf_nonneg hρ c, hcov := hcov, hpay := hpay }

/-- (v) Equilibria exist with failure priced in. -/
theorem failure_step_exists [Nonempty H] (E : Economy Sx J H) {F : Sx → J → Prop} {ρ a : Sx → J → ℝ}
    {c : Sx → J → I → ℝ} (hρ : ∀ s j, 0 ≤ ρ s j) (hcov : ∀ s, ∃ j, 0 < Rf F ρ a c s j)
    (hpay : ∀ j, ∃ s, 0 < Rf F ρ a c s j) {S : H → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) :
    ∃ S', Step (withFailure E F ρ a c hρ hcov hpay) S s S' :=
  step_exists _ hS s

/-- (v) Exactly one savings path with failure priced in. -/
theorem failure_path [Nonempty H] (E : Economy Sx J H) {F : Sx → J → Prop} {ρ a : Sx → J → ℝ}
    {c : Sx → J → I → ℝ} (hρ : ∀ s j, 0 ≤ ρ s j) (hcov : ∀ s, ∃ j, 0 < Rf F ρ a c s j)
    (hpay : ∀ j, ∃ s, 0 < Rf F ρ a c s j) {S0 : H → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → H → ℝ, (S 0 = S0 ∧ ∀ t, Step (withFailure E F ρ a c hρ hcov hpay) (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → H → ℝ, (T 0 = S0 ∧ ∀ t, Step (withFailure E F ρ a c hρ hcov hpay) (T t) (ω t) (T (t + 1))) →
        T = S :=
  path_exists_unique _ hS0 ω

/-- (iv)+(v) In an equilibrium of the failure economy, every project's branch delivers the equilibrium payoff to
its holders: for `j` with positive capacity, holders receive `R s j · u h j`, and `income` is the sum. -/
theorem equilibrium_branches (E : Economy Sx J H) {F : Sx → J → Prop} {ρ a : Sx → J → ℝ}
    {c : Sx → J → I → ℝ} (hρ : ∀ s j, 0 ≤ ρ s j) (hcov : ∀ s, ∃ j, 0 < Rf F ρ a c s j)
    (hpay : ∀ j, ∃ s, 0 < Rf F ρ a c s j) {S : H → ℝ} {q : J → ℝ} {u : H → J → ℝ}
    (_e : Eqm (withFailure E F ρ a c hρ hcov hpay) S q u) (s : Sx) (j : J)
    (hX : 0 < ∑ k, u k j) (st : St H) (hf : F s j → st.f = (∑ k, u k j) * a s j) (h : H) :
    (branch F ρ a c (fun k => u k j) s j st).h h = st.h h + (withFailure E F ρ a c hρ hcov hpay).R s j * u h j :=
  branch_delivers hX s j st hf h

end WindDownEmbed

end

#print axioms WindDownEmbed.wind_delivers
#print axioms WindDownEmbed.branch_delivers
#print axioms WindDownEmbed.failure_path
#print axioms WindDownEmbed.equilibrium_branches

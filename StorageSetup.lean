import CombinedCycle
import StorageCycle

/-! Stage 601 (draft): joint failure of every risky project inside the full cycle of stage 524, via storage.

Stage 600 removes `hcov` from the base cycle by adding a storage project. Stage 524's cycle runs on a stage-507
`FullCycle.Setup`, whose own `hcov` asks that in every state some project pays its owners something after effort and
after allowed claims. Here storage (index `none` of `Option J`) is carried through that layer: it has no claims
against it (`φ = 0`, `D = 0`) and the effort contract leaves its payoff unchanged (`κ = 1`, `m = 4`, so the owners'
factor `m / (4 κ)` is one). The risky projects keep their own effort contracts, claims and benchmark payoffs, and may
all pay nothing in the same state.

(i)   `storageSetup`: the risky setup plus storage is a stage-507 setup; its `hcov` holds because storage pays its
      owners exactly one in every state (`storage_net`).
(ii)  `storage_xpath`: stage 524's result applies: for any risk aversions `1 + δ_h > 0`, exactly one positive savings
      path for every sequence of states, joint failure of all risky projects included.
(iii) `storage_no_excess`: in stage 524's equilibrium, storage that is held sells above its unit cost; with unit cost
      at least one, its price exceeds the one unit it returns in every state. The holder pays a safekeeping fee and
      never receives a fixed gain (no riba), as in stage 600.

Assumed, not derived: the payoff columns including storage are independent (`hinj`, as stage 507 requires of any
setup). Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace StorageSetup
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ClaimsCycle FullCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Effort parameters with storage: `κ = 1`, `m = 4`. -/
def κS (κ : J → ℝ) : Option J → ℝ := fun o => o.elim 1 κ
def mS (m : J → ℝ) : Option J → ℝ := fun o => o.elim 4 m

/-- Claims with none against storage. -/
def claimsS (C : Claims Sx J Hh) : Claims Sx (Option J) Hh where
  D := fun s o => o.elim 0 (C.D s)
  φ := fun s o => o.elim 0 (C.φ s)
  z := C.z
  d := C.d
  ρ := C.ρ
  τ := C.τ
  hD := fun s o => by cases o with | none => exact le_refl 0 | some j => exact C.hD s j
  hφ := fun s o => by cases o with | none => exact le_refl 0 | some j => exact C.hφ s j
  hz := C.hz
  hz1 := C.hz1
  hd := C.hd
  hρ := C.hρ
  hρ1 := C.hρ1
  hτ0 := C.hτ0
  hτ1 := C.hτ1

/-- Benchmark payoffs with storage paying one. -/
def BS (B : Sx → J → ℝ) : Sx → Option J → ℝ := fun s o => o.elim 1 (B s)

omit [Fintype J] in
theorem κS_pos {κ : J → ℝ} (hκ : ∀ j, 0 < κ j) : ∀ o, 0 < κS κ o := fun o => by
  cases o with | none => exact one_pos | some j => exact hκ j

omit [Fintype J] in
theorem mS_pos {m : J → ℝ} (hm : ∀ j, 0 < m j) : ∀ o, 0 < mS m o := fun o => by
  cases o with | none => norm_num [mS] | some j => exact hm j

omit [Fintype Sx] in
omit [Fintype J] in
/-- Owners receive the whole storage payoff. -/
theorem owners_none {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (r : Sx → Option J → ℝ) (s : Sx) :
    owners (κS κ) (mS m) r s none = r s none := by
  unfold owners
  rw [EffortContract.pay_half (κS_pos hκ)]
  norm_num [κS, mS]

/-- After effort and claims, storage pays its owners exactly its payoff. -/
theorem storage_net {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (C : Claims Sx J Hh) {r : Sx → Option J → ℝ}
    (hr : ∀ s, 0 ≤ r s none) (s : Sx) :
    net (claimsS C) (owners (κS κ) (mS m) r) s none = r s none := by
  unfold net
  rw [owners_none hκ]
  change max (r s none - 0 * 0) 0 = r s none
  rw [mul_zero, sub_zero, max_eq_left (hr s)]

/-- Risky projects see their own effort contract and claims. -/
theorem net_some (κ m : J → ℝ) (C : Claims Sx J Hh) (r : Sx → Option J → ℝ) (s : Sx) (j : J) :
    net (claimsS C) (owners (κS κ) (mS m) r) s (some j) = net C (owners κ m fun s j => r s (some j)) s j :=
  rfl

/-- (i) The risky setup plus storage is a stage-507 setup. -/
def storageSetup [Nonempty Sx] (E : Economy Sx (Option J) Hh) (hS : ∀ s, E.R s none = 1) (κ m : J → ℝ)
    (C : Claims Sx J Hh) (B : Sx → J → ℝ) (γ : Hh → ℝ) (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    (hB : ∀ s j, 0 ≤ B s j) (hγ : ∀ h, 0 < γ h)
    (hpay : ∀ j, ∃ s, 0 < net C (owners κ m fun s j => E.R s (some j)) s j)
    (hnet : ∀ s j, 0 < net C (owners κ m fun s j => E.R s (some j)) s j → 0 < net C (owners κ m B) s j)
    (hinj : ∀ x y : Option J → ℝ, (∀ s, W (net (claimsS C) (owners (κS κ) (mS m) E.R)) x s
      = W (net (claimsS C) (owners (κS κ) (mS m) E.R)) y s) → x = y) :
    Setup Sx (Option J) Hh where
  E := E
  κ := κS κ
  m := mS m
  C := claimsS C
  B := BS B
  γ := γ
  hκ := κS_pos hκ
  hm := mS_pos hm
  hB := fun s o => by cases o with | none => exact zero_le_one | some j => exact hB s j
  hγ := hγ
  hcov := fun s => ⟨none, by
    rw [storage_net hκ C (fun s => by rw [hS]; exact zero_le_one), hS]; exact one_pos⟩
  hpay := fun o => by
    cases o with
    | none =>
      refine ⟨Classical.arbitrary Sx, ?_⟩
      rw [storage_net hκ C (fun s => by rw [hS]; exact zero_le_one), hS]; exact one_pos
    | some j => exact hpay j
  hnet := fun s o h => by
    cases o with
    | none =>
      rw [storage_net hκ C (fun _ => zero_le_one)]
      exact one_pos
    | some j =>
      rw [net_some] at h ⊢
      exact hnet s j h
  hinj := hinj

/-- (ii) Stage 524's unique path, with joint failure of every risky project allowed. -/
theorem storage_xpath [Nonempty Sx] [Nonempty Hh] (P : Setup Sx (Option J) Hh) {δ : Hh → ℝ}
    (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CombinedCycle.XStep P δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CombinedCycle.XStep P δ (T t) (ω t) (T (t + 1))) → T = S :=
  CombinedCycle.xpath_exists_unique P hδ hS0 ω

/-- (iii) In stage 524's equilibrium, any project held sells above its unit cost. -/
theorem no_excess_x {Jx : Type*} [Fintype Jx] (P : Setup Sx Jx Hh) {δ S : Hh → ℝ} {q : Jx → ℝ}
    {u : Hh → Jx → ℝ} (e : CombinedCycle.XEq P δ S q u) {j : Jx} (hj : 0 < ∑ h, u h j) :
    (eco P).c j < q j := by
  rw [e.clears j] at hj
  unfold supplyC at hj
  by_contra hle
  push Not at hle
  rw [max_eq_right (by linarith : q j - (eco P).c j ≤ 0), mul_zero] at hj
  linarith [min_le_left (0 : ℝ) ((eco P).K j)]

/-- (iii) With storage unit cost at least one, held storage costs more than the one unit it returns. -/
theorem storage_no_excess [Nonempty Sx] (P : Setup Sx (Option J) Hh) (hc1 : 1 ≤ P.E.c none) {δ S : Hh → ℝ}
    {q : Option J → ℝ} {u : Hh → Option J → ℝ} (e : CombinedCycle.XEq P δ S q u) (hheld : 0 < ∑ h, u h none) :
    1 < q none := by
  have := no_excess_x P e hheld
  change P.E.c none < q none at this
  linarith

end StorageSetup

end

#print axioms StorageSetup.storageSetup
#print axioms StorageSetup.storage_net
#print axioms StorageSetup.storage_xpath
#print axioms StorageSetup.storage_no_excess

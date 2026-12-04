import SequentialEconomy
import DynamicEconomy
import EnergyAllocation

/-! Stage 841: the productive ownership constitution as an equilibrium of the sequential economy.

Stages 795–832 proved the constitution's guarantees with prices, the fund's value, the members' contributions and
the return supplied. Here the constitution is placed inside the sequential economy of stage 840, where prices,
production, ownership dividends, households' choices and the funding of capital calls are determined jointly, and
each guarantee is re-derived from the equilibrium conditions.

**Returns from date values.** For a plan with value `a d` at date-event `d`, the capital it calls is
`S = Σ_d max(−a d, 0)`, what it pays out is `P = Σ_d max(a d, 0)`, and its gross return is `R = P/S`.
`return_equation`: `(R − 1) S = n` with `n = Σ_d a d`, the plan's value. `ret_ge_one`: `R ≥ 1` when `n ≥ 0`.

**The energy fund.** A fund that runs energy uses `u` (energy commodity `e u`, output commodity `o u`, output per
unit `a u`, capacity `cap u`) within a total energy limit `Eg` has production set `fundSet`, the image of the
stage 815 feasible set. It is compact, convex and contains inaction, so it is a legitimate enterprise of 839/840.
`fund_plan_815`: a value-maximising plan of this fund is `L t` for a feasible allocation `t` that is optimal in the
stage 815 problem with per-unit values `v u = a u · p (o u) − p (e u)`, now equilibrium prices; uses with negative
value get no energy (`neg_off`), and every use with energy earns at least as much as every use with spare capacity.

**`productive_ownership_equilibrium`.** In every sequential economy (840), with any number of households and
enterprises, one of which is the energy fund, there is an equilibrium at which jointly:
(i)   every enterprise maximises value, households are optimal within date-by-date budgets, markets clear;
(ii)  the energy fund's allocation is the 815 optimum at equilibrium prices, and its value equals the 815 value;
(iii) every enterprise's value `n_j` is non-negative, and if it calls capital (`S_j > 0`) its gross return
      `R_j ≥ 1` satisfies the stage 832 equation `(R_j − 1) S_j = n_j`;
(iv)  owners fund the calls pro rata: owner `i` pays `θ_ij S_j` and receives `θ_ij R_j S_j`; owners' payments sum to
      `S_j`; every owner's dividend `θ_ij n_j` is non-negative (no ownership claim defaults);
(v)   every owner's wealth is positive at every date, including dates with capital calls.

Not derived here (still supplied, or false in general): `S_j` is the value of pro-rata capital calls, not the
voluntary contribution schedule `S(R)` of 827/834; the investor's share `β` is a given ownership share, and the
832 guarantee that the investor receives exactly `Q` does not follow (the investor receives `β n_j`, which depends
on equilibrium prices and can be zero); the evidence inflow and the claims reserve of 824/829 are not part of the
economy; efficiency of the sequential equilibrium is not claimed (839 proves it with one budget per household).
-/

noncomputable section
open scoped BigOperators
open Finset GEOverlap MaximumTheorem ArrowDebreu

namespace ProductiveOwnershipGE

section Return
variable {D : Type*} [Fintype D]

/-- Capital called. -/
def callV (a : D → ℝ) : ℝ := ∑ d, max (-a d) 0
/-- Capital paid out. -/
def payV (a : D → ℝ) : ℝ := ∑ d, max (a d) 0
/-- Gross return. -/
def ret (a : D → ℝ) : ℝ := payV a / callV a

theorem callV_nonneg (a : D → ℝ) : 0 ≤ callV a := sum_nonneg (fun _ _ => le_max_right _ _)

theorem pay_sub_call (a : D → ℝ) : payV a - callV a = ∑ d, a d := by
  unfold payV callV
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun d _ => ?_)
  rcases le_total 0 (a d) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The stage 832 return equation, as an identity of date values. -/
theorem return_equation (a : D → ℝ) (h : 0 < callV a) : (ret a - 1) * callV a = ∑ d, a d := by
  unfold ret
  rw [sub_mul, div_mul_cancel₀ _ h.ne', one_mul, pay_sub_call]

theorem ret_ge_one (a : D → ℝ) (h : 0 < callV a) (hn : 0 ≤ ∑ d, a d) : 1 ≤ ret a := by
  unfold ret
  rw [le_div_iff₀ h, one_mul]
  have := pay_sub_call a
  linarith

end Return

section Fund
variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]

/-- The fund's plan from an energy allocation `t`. -/
def L (e o : ι → S) (a : ι → ℝ) (t : ι → ℝ) : S → ℝ := ∑ u, t u • DynamicEconomy.use (e u) (o u) (a u)

/-- The energy fund's production set. -/
def fundSet (e o : ι → S) (a cap : ι → ℝ) (Eg : ℝ) : Set (S → ℝ) :=
  L e o a '' {t | EnergyAllocation.feasible cap Eg t}

/-- Equilibrium per-unit values of the energy uses. -/
def v (p : S → ℝ) (e o : ι → S) (a : ι → ℝ) : ι → ℝ := fun u => a u * p (o u) - p (e u)

theorem val_L (p : S → ℝ) (e o : ι → S) (a t : ι → ℝ) :
    val p (L e o a t) = EnergyAllocation.value (v p e o a) t := by
  unfold L EnergyAllocation.value v
  have hs : ∀ (f : ι → S → ℝ), val p (∑ u, f u) = ∑ u, val p (f u) := by
    intro f
    simp only [MaximumTheorem.val, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hs]
  refine sum_congr rfl (fun u _ => ?_)
  rw [DynamicEconomy.val_smul, DynamicEconomy.val_use]
  ring

omit [Fintype S] in
theorem L_lin (e o : ι → S) (a t t' : ι → ℝ) (α β : ℝ) :
    L e o a (α • t + β • t') = α • L e o a t + β • L e o a t' := by
  unfold L
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib, ← smul_sum]

omit [Fintype S] in
theorem L_cont (e o : ι → S) (a : ι → ℝ) : Continuous (L e o a) := by
  unfold L
  exact continuous_finsetSum _ (fun u _ => (continuous_apply u).smul continuous_const)

omit [DecidableEq S] in
theorem feas_compact (cap : ι → ℝ) (Eg : ℝ) : IsCompact {t | EnergyAllocation.feasible cap Eg t} := by
  have hc : IsCompact (Set.pi Set.univ (fun i => Set.Icc 0 (cap i)) ∩ {x : ι → ℝ | ∑ i, x i ≤ Eg}) :=
    (isCompact_univ_pi (fun i => isCompact_Icc)).inter_right
      (isClosed_le (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  have e : {t | EnergyAllocation.feasible cap Eg t} =
      Set.pi Set.univ (fun i => Set.Icc 0 (cap i)) ∩ {x : ι → ℝ | ∑ i, x i ≤ Eg} := by
    ext t
    simp only [EnergyAllocation.feasible, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, Set.mem_ofPred_eq]
  rw [e]; exact hc

omit [DecidableEq S] in
theorem feas_convex (cap : ι → ℝ) (Eg : ℝ) : Convex ℝ {t | EnergyAllocation.feasible cap Eg t} := by
  rintro t ⟨ht, hts⟩ t' ⟨ht', hts'⟩ α β hα hβ hαβ
  refine ⟨fun u => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ht u).1, (ht' u).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : α * cap u + β * cap u = cap u := by rw [← add_mul, hαβ, one_mul]
    nlinarith [(ht u).2, (ht' u).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    have : α * Eg + β * Eg = Eg := by rw [← add_mul, hαβ, one_mul]
    nlinarith

omit [Fintype S] in
theorem fundSet_compact (e o : ι → S) (a cap : ι → ℝ) (Eg : ℝ) : IsCompact (fundSet e o a cap Eg) :=
  (feas_compact cap Eg).image (L_cont e o a)

omit [Fintype S] in
theorem fundSet_convex (e o : ι → S) (a cap : ι → ℝ) (Eg : ℝ) : Convex ℝ (fundSet e o a cap Eg) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ α β hα hβ hαβ
  exact ⟨α • t + β • t', feas_convex cap Eg ht ht' hα hβ hαβ, L_lin e o a t t' α β⟩

omit [Fintype S] in
theorem fundSet_zero (e o : ι → S) (a : ι → ℝ) {cap : ι → ℝ} {Eg : ℝ} (hcap : ∀ u, 0 ≤ cap u)
    (hE : 0 ≤ Eg) : (0 : S → ℝ) ∈ fundSet e o a cap Eg :=
  ⟨0, ⟨fun u => ⟨le_rfl, hcap u⟩, by simp [hE]⟩, by simp [L]⟩

/-- **The fund's value maximisation is the 815 allocation at equilibrium values.** -/
theorem fund_plan_815 {p : S → ℝ} {e o : ι → S} {a cap : ι → ℝ} {Eg : ℝ} {y : S → ℝ}
    (hy : y ∈ fundSet e o a cap Eg) (hopt : ∀ y' ∈ fundSet e o a cap Eg, val p y' ≤ val p y) :
    ∃ t, EnergyAllocation.feasible cap Eg t ∧ y = L e o a t ∧
      val p y = EnergyAllocation.value (v p e o a) t ∧
      ∀ t', EnergyAllocation.feasible cap Eg t' →
        EnergyAllocation.value (v p e o a) t' ≤ EnergyAllocation.value (v p e o a) t := by
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨t, ht, rfl, val_L p e o a t, fun t' ht' => ?_⟩
  rw [← val_L, ← val_L]
  exact hopt _ ⟨t', ht', rfl⟩

omit [Fintype S] [DecidableEq S] in
/-- At an 815 optimum a use with negative value gets no energy. -/
theorem neg_off [DecidableEq ι] {cap w t : ι → ℝ} {Eg : ℝ} (ht : EnergyAllocation.feasible cap Eg t)
    (hopt : ∀ t', EnergyAllocation.feasible cap Eg t' →
      EnergyAllocation.value w t' ≤ EnergyAllocation.value w t) (u : ι) (hu : w u < 0) : t u = 0 := by
  set t' : ι → ℝ := fun k => if k = u then 0 else t k with ht'
  have hle : ∀ k, t' k ≤ t k := fun k => by
    simp only [ht']; split_ifs <;> linarith [(ht.1 k).1]
  have hf : EnergyAllocation.feasible cap Eg t' := by
    refine ⟨fun k => ⟨?_, (hle k).trans (ht.1 k).2⟩, (sum_le_sum (fun k _ => hle k)).trans ht.2⟩
    simp only [ht']; split_ifs <;> linarith [(ht.1 k).1]
  have hd : EnergyAllocation.value w t - EnergyAllocation.value w t' = w u * t u := by
    unfold EnergyAllocation.value
    rw [← sum_sub_distrib]
    have : ∀ k, w k * t k - w k * t' k = if k = u then w k * t k else 0 := fun k => by
      simp only [ht']; split_ifs <;> ring
    simp only [this, sum_ite_eq', mem_univ, ite_true]
  have h := hopt t' hf
  have h0 := (ht.1 u).1
  by_contra hne
  have : w u * t u < 0 := mul_neg_of_neg_of_pos hu (lt_of_le_of_ne h0 (Ne.symm hne))
  linarith

end Fund

open SequentialEconomy

section GE
variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D] [Nonempty G]
  [DecidableEq D] [DecidableEq G]

omit [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G] in
theorem sum_vd (p x : D × G → ℝ) : ∑ d, vd p d x = val p x := by
  simp only [vd, MaximumTheorem.val]
  rw [Fintype.sum_prod_type]

/-- **The productive ownership constitution as a sequential equilibrium.** -/
theorem productive_ownership_equilibrium (E : SequentialEconomy.SeqEconomy I J D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (jF : J) (e o : ι → D × G) (a cap : ι → ℝ) (Eg : ℝ)
    (hF : E.Y jF = fundSet e o a cap Eg) :
    ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      -- (i) equilibrium
      ((∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) → E.U i x' ≤ E.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s)) ∧
      -- (ii) the energy fund's allocation is derived
      (∃ t, EnergyAllocation.feasible cap Eg t ∧ y jF = L e o a t ∧
        val p (y jF) = EnergyAllocation.value (v p e o a) t ∧
        (∀ t', EnergyAllocation.feasible cap Eg t' →
          EnergyAllocation.value (v p e o a) t' ≤ EnergyAllocation.value (v p e o a) t) ∧
        (∀ u, v p e o a u < 0 → t u = 0) ∧
        (∀ u w, u ≠ w → 0 < t u → t w < cap w → v p e o a w ≤ v p e o a u)) ∧
      -- (iii) returns and the 832 equation
      (∀ j, 0 ≤ ∑ d, vd p d (y j) ∧ ∑ d, vd p d (y j) = val p (y j) ∧
        (0 < callV (fun d => vd p d (y j)) →
          (ret (fun d => vd p d (y j)) - 1) * callV (fun d => vd p d (y j)) = ∑ d, vd p d (y j) ∧
          1 ≤ ret (fun d => vd p d (y j)))) ∧
      -- (iv) owners fund calls pro rata and no ownership claim defaults
      (∀ j, ∑ i, E.θ i j * callV (fun d => vd p d (y j)) = callV (fun d => vd p d (y j)) ∧
        ∀ i, 0 ≤ E.θ i j * ∑ d, vd p d (y j) ∧
          E.θ i j * payV (fun d => vd p d (y j)) - E.θ i j * callV (fun d => vd p d (y j)) =
            E.θ i j * ∑ d, vd p d (y j)) ∧
      -- (v) owners solvent at every date
      (∀ i d, 0 < vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)) := by
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ := E.sequential_equilibrium hss
  have hn : ∀ j, 0 ≤ ∑ d, vd p d (y j) := fun j => by
    rw [sum_vd]
    have h := (hy j).2 0 (E.Y_zero j)
    have h0 : val p (0 : D × G → ℝ) = 0 := by simp [MaximumTheorem.val]
    linarith
  refine ⟨p, hp, x, y, ⟨hy, hx, hf⟩, ?_, fun j => ⟨hn j, sum_vd p (y j), fun hc =>
    ⟨return_equation _ hc, ret_ge_one _ hc (hn j)⟩⟩, fun j => ⟨?_, fun i => ⟨mul_nonneg (E.θ_nonneg i j) (hn j),
    by rw [← mul_sub, pay_sub_call]⟩⟩, fun i d => E.owner_solvent_each_date p hp y (fun j => (hy j).1) i d⟩
  · have hyF : y jF ∈ fundSet e o a cap Eg := hF ▸ (hy jF).1
    have hoF : ∀ y' ∈ fundSet e o a cap Eg, val p y' ≤ val p (y jF) := fun y' h' => (hy jF).2 y' (hF ▸ h')
    obtain ⟨t, ht, hyt, hval, hopt⟩ := fund_plan_815 hyF hoF
    exact ⟨t, ht, hyt, hval, hopt, fun u hu => neg_off ht hopt u hu,
      fun u w huw hu hw => EnergyAllocation.exchange ht hopt huw hu hw⟩
  · rw [← sum_mul, E.θ_sum, one_mul]

end GE

end ProductiveOwnershipGE

#print axioms ProductiveOwnershipGE.pay_sub_call
#print axioms ProductiveOwnershipGE.return_equation
#print axioms ProductiveOwnershipGE.ret_ge_one
#print axioms ProductiveOwnershipGE.val_L
#print axioms ProductiveOwnershipGE.fundSet_compact
#print axioms ProductiveOwnershipGE.fundSet_convex
#print axioms ProductiveOwnershipGE.fundSet_zero
#print axioms ProductiveOwnershipGE.fund_plan_815
#print axioms ProductiveOwnershipGE.neg_off
#print axioms ProductiveOwnershipGE.productive_ownership_equilibrium

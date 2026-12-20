import MultiIssueEquilibrium

/-! Stage 415: a new issue and the same-date secondary market, in joint equilibrium.

Stage 414 cleared several *new* issues at once. Here existing shares also trade on the
same date. The new feature is a wealth effect: households who already own shares are
richer when the secondary price is higher, and they spend part of that wealth on the new
issue, so the two markets are linked.

Proved:

(i) `general_exists`: for any assets whose supplies are continuous in their own price
    (new issues with the stage-408 supply, existing shares with fixed supply) and any
    demand continuous in all prices that meets the usual box boundary conditions, all
    markets clear at once (from stage 414's `zero_exists`);
(ii) `log_secondary_exists`: households with cash `c i`, existing shares `a i`, and log
     utility over the new issue, the existing shares and retained cash spend the fixed shares
     `α i`, `β i` (with `α i + β i ≤ 1`) of wealth `c i + q_old · a i` on them. Suppose
     someone spends cash on each asset, and existing holders taken together do not spend
     all their share wealth on existing shares (`∑ (1 − β i) a i > 0`). Then there are
     positive prices at which the secondary market clears, the new issue clears at
     optimal capacity, and production is funded from proceeds. The secondary price is
     `∑ β c / ∑ (1 − β) a`;
(iii) `no_seller_no_clearing`: if every holder spends all of its share wealth on existing
     shares (`∑ (1 − β i) a i = 0`) and some cash goes to them, the secondary market
     clears at **no** positive price; the seller condition in (ii) is substantive;
(iv) example: one household with cash 2, one share, `α = 1/2`, `β = 1/4`, and `θ = 3/4`.
     The secondary price is 2/3, the new-issue price is 4/3, and new capacity is 1.

Not proved here: that the fixed-share rule is each household's optimum (that is the
log/Cobb–Douglas demand of the accepted `CobbDouglasDemand` stage, not re-derived),
CRRA households other than log, and uniqueness. -/
noncomputable section
open scoped BigOperators
open Set

namespace SecondaryJoint
open JointProduction MultiIssueEquilibrium

/-- General joint clearing with continuous supplies. -/
theorem general_exists {J : Type*} [Fintype J] (lo hi : J → ℝ) (hlh : lo ≤ hi)
    (sup : J → ℝ → ℝ) (hs : ∀ j, Continuous (sup j)) (D : (J → ℝ) → J → ℝ)
    (hD : ∀ j, ContinuousOn (fun q => D q j) (Icc lo hi))
    (hlow : ∀ q ∈ Icc lo hi, ∀ j, q j = lo j → sup j (lo j) ≤ D q j)
    (hhigh : ∀ q ∈ Icc lo hi, ∀ j, q j = hi j → D q j ≤ sup j (hi j)) :
    ∃ q ∈ Icc lo hi, ∀ j, D q j = sup j (q j) := by
  obtain ⟨q, hq, hz⟩ := zero_exists lo hi hlh (fun q j => D q j - sup j (q j))
    (fun j => (hD j).sub ((hs j).comp (continuous_apply j)).continuousOn)
    (fun q hq j hj => by
      show 0 ≤ D q j - sup j (q j)
      rw [hj]; linarith [hlow q hq j hj])
    (fun q hq j hj => by
      show D q j - sup j (q j) ≤ 0
      rw [hj]; linarith [hhigh q hq j hj])
  exact ⟨q, hq, fun j => sub_eq_zero.mp (hz j)⟩

/-! ### Log households with existing shares -/

structure Households (I : Type*) where
  c : I → ℝ
  a : I → ℝ
  α : I → ℝ
  β : I → ℝ
  c_nn : ∀ i, 0 ≤ c i
  a_nn : ∀ i, 0 ≤ a i
  α_nn : ∀ i, 0 ≤ α i
  β_nn : ∀ i, 0 ≤ β i
  budget : ∀ i, α i + β i ≤ 1

variable {I : Type*} [Fintype I]

def wealth (H : Households I) (qo : ℝ) (i : I) : ℝ := H.c i + qo * H.a i

/-- Aggregate demand for the new issue. -/
def newDemand (H : Households I) (qn qo : ℝ) : ℝ := (∑ i, H.α i * wealth H qo i) / qn

/-- Aggregate demand for existing shares. -/
def oldDemand (H : Households I) (qo : ℝ) : ℝ := (∑ i, H.β i * wealth H qo i) / qo

def oldSupply (H : Households I) : ℝ := ∑ i, H.a i

theorem old_spending (H : Households I) (qo : ℝ) :
    ∑ i, H.β i * wealth H qo i = ∑ i, H.β i * H.c i + qo * ∑ i, H.β i * H.a i := by
  unfold wealth
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem supply_split (H : Households I) :
    oldSupply H = ∑ i, (1 - H.β i) * H.a i + ∑ i, H.β i * H.a i := by
  unfold oldSupply
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Joint equilibrium of the new issue and the secondary market. -/
structure SecJoint (H : Households I) (θ K qn qo : ℝ) : Prop where
  new_pos : 0 < qn
  old_pos : 0 < qo
  firm_optimal : supplyAt θ K qn ∈ Icc 0 K ∧
    ∀ x ∈ Icc 0 K, profit θ qn x ≤ profit θ qn (supplyAt θ K qn)
  new_clears : newDemand H qn qo = supplyAt θ K qn
  old_clears : oldDemand H qo = oldSupply H
  funded : cost θ (supplyAt θ K qn) ≤ qn * supplyAt θ K qn

theorem log_secondary_exists (H : Households I) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 < K)
    (hA : 0 < ∑ i, H.α i * H.c i) (hB : 0 < ∑ i, H.β i * H.c i)
    (hR : 0 < ∑ i, (1 - H.β i) * H.a i) :
    ∃ qn qo, SecJoint H θ K qn qo := by
  set B := ∑ i, H.β i * H.c i
  set R := ∑ i, (1 - H.β i) * H.a i
  set P := ∑ i, H.β i * H.a i
  set qo := B / R with hqo
  have hqo0 : 0 < qo := div_pos hB hR
  have hold : oldDemand H qo = oldSupply H := by
    unfold oldDemand
    rw [div_eq_iff hqo0.ne', old_spending, supply_split, hqo]
    field_simp
    ring
  -- spending on the new issue
  set A := ∑ i, H.α i * wealth H qo i
  have hA' : 0 < A := by
    refine lt_of_lt_of_le hA (Finset.sum_le_sum fun i _ => ?_)
    unfold wealth
    have := mul_nonneg hqo0.le (H.a_nn i)
    nlinarith [H.α_nn i]
  set g : ℝ → ℝ := fun q => q * supplyAt θ K q
  have hg : Continuous g := continuous_id.mul (supply_continuous θ K)
  set hi := 1 + A / θ + A / K
  have hhi : 0 ≤ hi := by have := div_pos hA' hθ; have := div_pos hA' hK; linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hghi : A ≤ g hi := by
    have h1 : A / θ ≤ hi := by have := div_pos hA' hK; linarith
    have h2 : A / K ≤ hi := by have := div_pos hA' hθ; linarith
    rw [div_le_iff₀ hθ] at h1
    rw [div_le_iff₀ hK] at h2
    show A ≤ hi * min (θ * hi) K
    rcases min_choice (θ * hi) K with h | h <;> rw [h]
    · have : 1 ≤ hi := by have := div_pos hA' hθ; have := div_pos hA' hK; linarith
      nlinarith
    · linarith
  obtain ⟨qn, hqmem, hqn⟩ := intermediate_value_Icc hhi hg.continuousOn
    (show A ∈ Icc (g 0) (g hi) from ⟨by rw [hg0]; exact hA'.le, hghi⟩)
  have hqn0 : 0 < qn := by
    rcases hqmem.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, hg0] at hqn; linarith
  refine ⟨qn, qo, ⟨hqn0, hqo0, supply_optimal hθ hK hqn0, ?_, hold, funded hθ hK hqn0⟩⟩
  unfold newDemand
  rw [div_eq_iff hqn0.ne']
  have : qn * supplyAt θ K qn = A := hqn
  linarith

/-- Without willing sellers, the secondary market clears at no positive price. -/
theorem no_seller_no_clearing (H : Households I) (hB : 0 < ∑ i, H.β i * H.c i)
    (hR : ∑ i, (1 - H.β i) * H.a i = 0) {qo : ℝ} (hqo : 0 < qo) :
    oldDemand H qo ≠ oldSupply H := by
  intro h
  unfold oldDemand at h
  rw [div_eq_iff hqo.ne', old_spending, supply_split, hR] at h
  linarith

/-! ### Example -/

def exH : Households Unit where
  c := fun _ => 2
  a := fun _ => 1
  α := fun _ => 1 / 2
  β := fun _ => 1 / 4
  c_nn := fun _ => by norm_num
  a_nn := fun _ => by norm_num
  α_nn := fun _ => by norm_num
  β_nn := fun _ => by norm_num
  budget := fun _ => by norm_num

theorem example_joint : SecJoint exH (3 / 4) 10 (4 / 3) (2 / 3) := by
  refine ⟨by norm_num, by norm_num, supply_optimal (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, funded (by norm_num) (by norm_num) (by norm_num)⟩
  · norm_num [newDemand, wealth, exH, supplyAt]
  · norm_num [oldDemand, oldSupply, wealth, exH]


/-- Non-vacuity witness for `log_secondary_exists` on `exH` (cash `2`,
old holdings `1`, shares `α = 1 / 2`, `β = 1 / 4`) with `θ = 3 / 4`,
`K = 10`: the three sums are `1`, `1 / 2` and `3 / 4`, all positive,
the headline gives a joint new-issue and secondary equilibrium, and
`example_joint` identifies prices `qn = 4 / 3`, `qo = 2 / 3`. -/
theorem witness_log_secondary_exists :
    (∑ i : Unit, exH.α i * exH.c i = 1) ∧
    (∑ i : Unit, exH.β i * exH.c i = 1 / 2) ∧
    (∑ i : Unit, (1 - exH.β i) * exH.a i = 3 / 4) ∧
    (∃ qn qo : ℝ, SecJoint exH (3 / 4) 10 qn qo) ∧
    SecJoint exH (3 / 4) 10 (4 / 3) (2 / 3) := by
  refine ⟨by norm_num [exH], by norm_num [exH], by norm_num [exH], ?_,
    example_joint⟩
  exact log_secondary_exists exH (by norm_num) (by norm_num)
    (by norm_num [exH]) (by norm_num [exH]) (by norm_num [exH])

/-- NEGATIVE for `log_secondary_exists`, dropping the named hypothesis
`hθ : 0 < θ`. Same `exH` and `K = 10` with `θ = 0`: supply at any
price is `min 0 10 = 0`, but profit `qn * x` over `Icc 0 10` is
maximised at `x = 10`, not at `0`, when `qn > 0`; so the firm
optimality part of `SecJoint` cannot hold and no joint equilibrium
exists. -/
theorem log_secondary_exists_NEGATIVE :
    ¬ (0 < (0 : ℝ)) ∧
    ¬ ∃ qn qo : ℝ, SecJoint exH 0 10 qn qo := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨qn, qo, hj⟩
  have hopt := hj.firm_optimal.2 10 ⟨by norm_num, by norm_num⟩
  norm_num [profit, cost, supplyAt] at hopt
  linarith [hj.new_pos]
end SecondaryJoint

#print axioms SecondaryJoint.general_exists
#print axioms SecondaryJoint.log_secondary_exists
#print axioms SecondaryJoint.no_seller_no_clearing
#print axioms SecondaryJoint.example_joint
#print axioms SecondaryJoint.witness_log_secondary_exists
#print axioms SecondaryJoint.log_secondary_exists_NEGATIVE

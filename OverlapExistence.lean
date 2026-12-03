import OverlapUniqueness
import MultiIssueEquilibrium

/-! Stage 489 (draft): existence of the joint equilibrium with overlapping payoffs under common
beliefs.

Stage 483 proved that the joint issue equilibrium with overlapping payoffs is unique, but not
that it exists; stage 488 proved that, at given prices, a log household has a Kelly portfolio.
Here existence is proved when all households share the same beliefs `π`.

Write `St = Σ_h S_h` for total savings, `U_j = min(θ_j q_j, K_j)` for aggregate supply at prices
`q`, and `W_s = Σ_j R s j U_j` for the resulting state wealth. The state prices implied by `U`
are `p_s = St π_s / W_s`, and the issue prices they imply are `q'_j = Σ_s p_s R s j`. An
equilibrium price vector is a fixed point of `q ↦ q'`.

(i) `lowPrice`, `highPrice`: on a box `[lo, hi]` the map is well defined and maps the box into
    itself. `lo` uses one state in which each issue pays; `hi` uses the floor on state wealth
    that the box guarantees.
(ii) `priceMap_continuous`: the map is continuous on the box (state wealth is bounded below by a
    positive constant there), so Brouwer gives a fixed point.
(iii) `overlap_exists`: at the fixed point `q`, every household holds `u_h = (S_h/St)·U`. The
    budget identity `Σ_j q_j U_j = St` holds because the implied prices reproduce state wealth,
    and every reservation price equals `q_j`, so `OverlapEq` holds.

Not proved: existence with heterogeneous beliefs (the state-price reduction needs a common
`π`), and an issue that pays nothing in every state (no positive price can clear it). -/
noncomputable section
open scoped BigOperators
open Set

namespace OverlapExistence
open OverlapUniqueness JointProduction MultiIssueEquilibrium

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Aggregate supply at a price vector. -/
def supplyQ (θ K : J → ℝ) (q : J → ℝ) : J → ℝ := fun j => supplyAt (θ j) (K j) (q j)

/-- Capital-value ceiling of state wealth. -/
def wealthCap (R : Sx → J → ℝ) (K : J → ℝ) (s : Sx) : ℝ := ∑ j, R s j * K j

/-- A lower bound for the price of each issue, from one state in which it pays. -/
def lowPrice (St : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (M : Sx → ℝ) (s0 : J → Sx) (j : J) : ℝ :=
  St * π (s0 j) / M (s0 j) * R (s0 j) j

/-- The state-wealth floor guaranteed on the price box. -/
def floorWealth (θ K lo : J → ℝ) (R : Sx → J → ℝ) (s : Sx) : ℝ :=
  ∑ j, R s j * supplyAt (θ j) (K j) (lo j)

/-- An upper bound for the price of each issue. -/
def highPrice (St : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (w : Sx → ℝ) (j : J) : ℝ :=
  ∑ s, St * π s / w s * R s j

/-- The issue prices implied by aggregate holdings `U` and common beliefs `π`. -/
def impliedPrice (St : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (U : J → ℝ) (j : J) : ℝ :=
  ∑ s, St * π s / W R U s * R s j

/-- One step of the price map: supply at `q`, then the prices implied by the resulting wealth. -/
def priceMap (θ K : J → ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (St : ℝ) (q : J → ℝ) : J → ℝ :=
  fun j => impliedPrice St π R (supplyQ θ K q) j

/-- **Stage 489.** With common beliefs, an equilibrium with overlapping payoffs exists. -/
theorem overlap_exists [Nonempty Sx] [Nonempty J] [Nonempty Hh]
    (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) :
    ∃ q u, OverlapEq θ K (fun _ => π) R S q u := by
  classical
  set St : ℝ := ∑ h, S h with hStdef
  have hSt : 0 < St := by
    rw [hStdef]
    exact Finset.sum_pos (fun h _ => hS h) Finset.univ_nonempty
  set M : Sx → ℝ := wealthCap R K with hMdef
  have hMpos : ∀ s, 0 < M s := by
    intro s
    rw [hMdef]
    unfold wealthCap
    obtain ⟨j, hj⟩ := hcov s
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hR s k) (hK k).le)
      ⟨j, Finset.mem_univ j, mul_pos hj (hK j)⟩
  set s0 : J → Sx := fun j => Classical.choose (hpay j) with hs0def
  have hs0 : ∀ j, 0 < R (s0 j) j := by
    intro j
    rw [hs0def]
    exact Classical.choose_spec (hpay j)
  set lo : J → ℝ := lowPrice St π R M s0 with hlodef
  have hlo0 : ∀ j, 0 < lo j := by
    intro j
    rw [hlodef]
    unfold lowPrice
    have h1 := hπ (s0 j)
    have h2 := hMpos (s0 j)
    have h3 := hs0 j
    positivity
  have hsupply_nonneg : ∀ (θ' K' q' : ℝ), 0 < θ' → 0 < K' → 0 < q' → 0 ≤ supplyAt θ' K' q' := by
    intro θ' K' q' h1 h2 h3
    unfold supplyAt
    exact le_min (mul_pos h1 h3).le h2.le
  set w : Sx → ℝ := floorWealth θ K lo R with hwdef
  have hw0 : ∀ s, 0 < w s := by
    intro s
    rw [hwdef]
    unfold floorWealth
    obtain ⟨j, hj⟩ := hcov s
    refine Finset.sum_pos' (fun k _ => mul_nonneg (hR s k)
      (hsupply_nonneg (θ k) (K k) (lo k) (hθ k) (hK k) (hlo0 k)))
      ⟨j, Finset.mem_univ j, ?_⟩
    have hsupply : 0 < supplyAt (θ j) (K j) (lo j) :=
      lt_min (mul_pos (hθ j) (hlo0 j)) (hK j)
    exact mul_pos hj hsupply
  set hi : J → ℝ := highPrice St π R w with hhidef
  have hfloorM : ∀ s, w s ≤ M s := by
    intro s
    rw [hwdef, hMdef]
    unfold floorWealth wealthCap
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hR s j)
  have hlh : lo ≤ hi := by
    intro j
    have h1 : St * π (s0 j) / M (s0 j) * R (s0 j) j
        ≤ St * π (s0 j) / w (s0 j) * R (s0 j) j := by
      refine mul_le_mul_of_nonneg_right ?_ (hR (s0 j) j)
      exact div_le_div_of_nonneg_left (mul_pos hSt (hπ (s0 j))).le (hw0 (s0 j)) (hfloorM (s0 j))
    have h2 : St * π (s0 j) / w (s0 j) * R (s0 j) j ≤ hi j := by
      rw [hhidef]
      unfold highPrice
      refine Finset.single_le_sum (f := fun s => St * π s / w s * R s j)
        (fun s _ => ?_) (Finset.mem_univ (s0 j))
      have hnn : 0 ≤ St * π s / w s * R s j :=
        mul_nonneg (div_pos (mul_pos hSt (hπ s)) (hw0 s)).le (hR s j)
      exact hnn
    rw [hlodef]
    unfold lowPrice
    exact h1.trans h2
  have hsupplymono : ∀ {q q' : J → ℝ}, q ≤ q' →
      ∀ j, supplyAt (θ j) (K j) (q j) ≤ supplyAt (θ j) (K j) (q' j) := by
    intro q q' hq j
    unfold supplyAt
    exact min_le_min (mul_le_mul_of_nonneg_left (hq j) (hθ j).le) le_rfl
  have hWlow : ∀ q ∈ Icc lo hi, ∀ s, w s ≤ W R (supplyQ θ K q) s := by
    intro q hq s
    rw [hwdef]
    unfold floorWealth W supplyQ
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsupplymono hq.1 j) (hR s j)
  have hWup : ∀ q ∈ Icc lo hi, ∀ s, W R (supplyQ θ K q) s ≤ M s := by
    intro q hq s
    rw [hMdef]
    unfold wealthCap W supplyQ
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hR s j)
  have hWpos : ∀ q ∈ Icc lo hi, ∀ s, 0 < W R (supplyQ θ K q) s :=
    fun q hq s => lt_of_lt_of_le (hw0 s) (hWlow q hq s)
  have hmaplo : ∀ q ∈ Icc lo hi, ∀ j, lo j ≤ priceMap θ K π R St q j := by
    intro q hq j
    have hterm : ∀ s, 0 ≤ St * π s / W R (supplyQ θ K q) s * R s j := fun s => by
      have h1 := div_pos (mul_pos hSt (hπ s)) (hWpos q hq s)
      exact mul_nonneg h1.le (hR s j)
    have hsingle : St * π (s0 j) / W R (supplyQ θ K q) (s0 j) * R (s0 j) j
        ≤ priceMap θ K π R St q j := by
      unfold priceMap impliedPrice
      exact Finset.single_le_sum (f := fun s => St * π s / W R (supplyQ θ K q) s * R s j)
        (fun s _ => hterm s) (Finset.mem_univ (s0 j))
    have hstep : St * π (s0 j) / M (s0 j) * R (s0 j) j
        ≤ St * π (s0 j) / W R (supplyQ θ K q) (s0 j) * R (s0 j) j := by
      refine mul_le_mul_of_nonneg_right ?_ (hR (s0 j) j)
      exact div_le_div_of_nonneg_left (mul_pos hSt (hπ (s0 j))).le (hWpos q hq (s0 j))
        (hWup q hq (s0 j))
    rw [hlodef]
    unfold lowPrice
    exact hstep.trans hsingle
  have hmaphi : ∀ q ∈ Icc lo hi, ∀ j, priceMap θ K π R St q j ≤ hi j := by
    intro q hq j
    rw [hhidef]
    unfold highPrice priceMap impliedPrice
    exact Finset.sum_le_sum fun s _ => by
      refine mul_le_mul_of_nonneg_right ?_ (hR s j)
      exact div_le_div_of_nonneg_left (mul_pos hSt (hπ s)).le (hw0 s) (hWlow q hq s)
  have hcont_supply : ∀ j, Continuous (fun q : J → ℝ => supplyAt (θ j) (K j) (q j)) :=
    fun j => (supply_continuous (θ j) (K j)).comp (continuous_apply j)
  have hcont_W : ∀ s, Continuous (fun q : J → ℝ => W R (supplyQ θ K q) s) := by
    intro s
    unfold W supplyQ
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_supply j)
  have hcont_term : ∀ (s : Sx) (j : J),
      ContinuousOn (fun q : J → ℝ => St * π s / W R (supplyQ θ K q) s * R s j) (Icc lo hi) := by
    intro s j
    refine ContinuousOn.mul ?_ continuousOn_const
    exact ContinuousOn.div continuousOn_const (hcont_W s).continuousOn
      (fun q hq => (hWpos q hq s).ne')
  have hcont_map : ∀ j, ContinuousOn (fun q : J → ℝ => priceMap θ K π R St q j) (Icc lo hi) := by
    intro j
    unfold priceMap impliedPrice
    exact continuousOn_finsetSum _ fun s _ => hcont_term s j
  have hcont : Continuous (fun q : Icc lo hi => priceMap θ K π R St q.1) := by
    refine continuous_pi fun j => ?_
    exact (hcont_map j).comp_continuous continuous_subtype_val (fun x => x.2)
  let f : C(Icc lo hi, Icc lo hi) :=
    ⟨fun q => ⟨priceMap θ K π R St q.1, hmaplo q.1 q.2, hmaphi q.1 q.2⟩, hcont.subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (Icc lo hi) (convex_Icc lo hi) isCompact_Icc
    ⟨lo, left_mem_Icc.mpr hlh⟩ f
  have hfix : priceMap θ K π R St x.1 = x.1 := congrArg Subtype.val hx
  set q : J → ℝ := x.1 with hqdef
  have hqpos : ∀ j, 0 < q j := fun j => lt_of_lt_of_le (hlo0 j) (x.2.1 j)
  set U : J → ℝ := supplyQ θ K q with hUdef
  have hWUpos : ∀ s, 0 < W R U s := fun s => hWpos q x.2 s
  have hfixq : ∀ j, q j = impliedPrice St π R U j := by
    intro j
    have h := congrFun hfix j
    simpa [priceMap, U] using h.symm
  have hqU : ∑ j, q j * U j = St := by
    have hsplit : ∀ j, q j * U j
        = ∑ s, St * π s / W R U s * (R s j * U j) := by
      intro j
      rw [hfixq j]
      unfold impliedPrice
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    calc ∑ j, q j * U j
        = ∑ j, ∑ s, St * π s / W R U s * (R s j * U j) :=
          Finset.sum_congr rfl fun j _ => hsplit j
      _ = ∑ s, ∑ j, St * π s / W R U s * (R s j * U j) := Finset.sum_comm
      _ = ∑ s, St * π s / W R U s * (∑ j, R s j * U j) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ s, St * π s / W R U s * W R U s := by simp only [W]
      _ = ∑ s, St * π s := Finset.sum_congr rfl fun s _ => by
            have h := (hWUpos s).ne'
            field_simp
      _ = St := by rw [← Finset.mul_sum, hπ1, mul_one]
  set u : Hh → J → ℝ := fun h j => (S h / St) * U j with hudef
  have hWu : ∀ h s, W R (u h) s = (S h / St) * W R U s := by
    intro h s
    rw [hudef]
    unfold W
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hbudget : ∀ h, ∑ j, q j * u h j = S h := by
    intro h
    have hstep : ∑ j, q j * u h j = (S h / St) * ∑ j, q j * U j := by
      rw [hudef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hstep, hqU, div_mul_cancel₀ _ hSt.ne']
  have hresv : ∀ h j, resv π R (S h) (u h) j = q j := by
    intro h j
    have hterm : ∀ s, S h * (π s * R s j / W R (u h) s) = St * π s / W R U s * R s j := by
      intro s
      rw [hWu h s]
      have hSh : S h ≠ 0 := (hS h).ne'
      have hSt0 : St ≠ 0 := hSt.ne'
      have hW0 : W R U s ≠ 0 := (hWUpos s).ne'
      field_simp
    unfold resv
    rw [hfixq j, Finset.mul_sum]
    unfold impliedPrice
    exact Finset.sum_congr rfl fun s _ => hterm s
  refine ⟨q, u, hqpos, ?_, ?_⟩
  · intro h
    refine ⟨?_, hbudget h, ?_, ?_, ?_⟩
    · intro j
      rw [hudef]
      exact mul_nonneg (div_pos (hS h) hSt).le
        (hsupply_nonneg (θ j) (K j) (q j) (hθ j) (hK j) (hqpos j))
    · intro s
      rw [hWu h s]
      exact mul_pos (div_pos (hS h) hSt) (hWUpos s)
    · intro j
      exact (hresv h j).le
    · intro j _
      exact hresv h j
  · intro j
    rw [hudef]
    have hsum : ∑ h, (S h / St) * U j = (∑ h, S h / St) * U j := (Finset.sum_mul ..).symm
    rw [hsum]
    have hsumS : ∑ h, S h / St = 1 := by
      rw [← Finset.sum_div, ← hStdef]
      exact div_self hSt.ne'
    rw [hsumS, one_mul]
    rfl

end OverlapExistence

#print axioms OverlapExistence.overlap_exists

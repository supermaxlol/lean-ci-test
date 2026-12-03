import OverlapHeteroExistence

/-! Stage 514 (draft): prices that anticipate how projects will be run.

In stage 501 unit holders vote on designs after prices are set, and prices do not anticipate the vote. Here each
project can be run under any mixture of finitely many designs `D t` (stage 501 is the case of two designs), households
share beliefs `π`, total savings are `A`, and supply has start-up and convex costs and a capacity limit.

(i) `planner`, `planner_vi`: the programme over design-specific capacities has a maximiser, with its variational
    inequality.
(ii) `exists_eq`: an equilibrium `AEq` exists: prices, total holdings and mixtures such that holdings satisfy the
     Kuhn–Tucker conditions at the payoffs of the chosen mixtures, supply clears, and no design is worth more than
     the price of its project.
(iii) `no_design_better`: at these prices no affordable portfolio under any other mixtures gives higher expected log
      wealth than the market portfolio under the chosen mixtures.
(iv) `unanimous`: a holder of any positive fraction of the market prefers the chosen mixtures to every alternative,
     project by project or jointly. So the vote is unanimous and prices anticipate it.
(v) `wealth_unique`: state wealth, total capacities and the prices of financed projects are unique.

Limits: common beliefs and proportional owners. Founders' surplus and private losses are excluded. With different
beliefs owners disagree, and prices that anticipate a majority vote remain open. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace AnticipatedControl
open OverlapUniqueness OverlapHeteroExistence

variable {Sx J T : Type*} [Fintype Sx] [Fintype J] [Fintype T]

/-- State wealth from design-specific capacities. -/
def WD (D : T → Sx → J → ℝ) (p : T → J → ℝ) (s : Sx) : ℝ := ∑ t, W (D t) (p t) s

/-- Payoffs under mixtures. -/
def mix (D : T → Sx → J → ℝ) (a : T → J → ℝ) (s : Sx) (j : J) : ℝ := ∑ t, a t j * D t s j

/-- Marginal value of capacity under a design. -/
def mr (π : Sx → ℝ) (D : T → Sx → J → ℝ) (A : ℝ) (w : Sx → ℝ) (t : T) (j : J) : ℝ :=
  A * ∑ s, π s * D t s j / w s

/-- The programme's objective. -/
def Phi (θ c : J → ℝ) (π : Sx → ℝ) (D : T → Sx → J → ℝ) (A : ℝ) (p : T → J → ℝ) : ℝ :=
  A * ∑ s, π s * Real.log (WD D p s) - costs θ c p

/-- Upper bound on state wealth. -/
def Md (D : T → Sx → J → ℝ) (K : J → ℝ) : ℝ := ∑ t, Mb (D t) K + 1

theorem Mb_nonneg {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {K : J → ℝ} (hK : ∀ j, 0 < K j) :
    0 ≤ Mb R K := by
  have : 0 ≤ ∑ s, ∑ j, R s j * K j :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hK j).le
  unfold Mb; linarith

theorem WD_le {D : T → Sx → J → ℝ} (hD : ∀ t s j, 0 ≤ D t s j) {K : J → ℝ} (hK : ∀ j, 0 < K j)
    {p : T → J → ℝ} (hf : Feas K p) (s : Sx) : WD D p s ≤ Md D K := by
  have h1 : WD D p s ≤ ∑ t, Mb (D t) K :=
    Finset.sum_le_sum fun t _ => wealth_le (hD t) hK hf t s
  unfold Md; linarith

omit [Fintype Sx] in
theorem WD_nonneg {D : T → Sx → J → ℝ} (hD : ∀ t s j, 0 ≤ D t s j) {p : T → J → ℝ}
    (hp : ∀ t j, 0 ≤ p t j) (s : Sx) : 0 ≤ WD D p s :=
  Finset.sum_nonneg fun t _ => wealth_nonneg (hD t) (hp t) s

omit [Fintype Sx] in
theorem WD_seg (D : T → Sx → J → ℝ) (u v : T → J → ℝ) (x : ℝ) (s : Sx) :
    WD D (fun t j => u t j + x * (v t j - u t j)) s
      = WD D u s + x * (WD D v s - WD D u s) := by
  unfold WD W
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring

/-- Wealth floor. -/
def flr (π : Sx → ℝ) (L A E : ℝ) (s : Sx) : ℝ := Real.exp (L - (A * L - E) / (A * π s))

theorem wealth_floor {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    {D : T → Sx → J → ℝ} (hD : ∀ t s j, 0 ≤ D t s j) {A : ℝ} (hA : 0 < A) {p : T → J → ℝ}
    (hf : Feas K p) (hW : ∀ s, 0 < WD D p s) {E : ℝ} (hE : E ≤ Phi θ c π D A p) (s : Sx) :
    flr π (Real.log (Md D K)) A E s ≤ WD D p s := by
  set L := Real.log (Md D K) with hL
  have hterm : ∀ s, 0 ≤ A * (π s * (L - Real.log (WD D p s))) := fun s =>
    mul_nonneg hA.le (mul_nonneg (hπ s).le
      (sub_nonneg.2 (Real.log_le_log (hW s) (WD_le hD hK hf s))))
  have hsum : ∑ s, A * (π s * (L - Real.log (WD D p s)))
      = A * L - A * ∑ s, π s * Real.log (WD D p s) := by
    rw [← Finset.mul_sum, ← mul_sub]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  have hcost : 0 ≤ costs θ c p := Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (hc0 j) (Finset.sum_nonneg fun h _ => hf.1 h j))
      (div_nonneg (sq_nonneg _) (by have := hθ j; linarith))
  have h1 : A * (π s * (L - Real.log (WD D p s))) ≤ A * L - E := by
    have a1 := Finset.single_le_sum (f := fun s => A * (π s * (L - Real.log (WD D p s))))
      (fun x _ => hterm x) (Finset.mem_univ s)
    rw [hsum] at a1
    unfold Phi at hE
    linarith
  have h2 : L - Real.log (WD D p s) ≤ (A * L - E) / (A * π s) := by
    rw [le_div_iff₀ (mul_pos hA (hπ s))]; linarith
  calc flr π L A E s ≤ Real.exp (Real.log (WD D p s)) := by
        unfold flr; exact Real.exp_le_exp.2 (by linarith)
    _ = WD D p s := Real.exp_log (hW s)

/-- (i) The programme has a maximiser. -/
theorem planner [Nonempty T] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    {D : T → Sx → J → ℝ} (hD : ∀ t s j, 0 ≤ D t s j) (hcov : ∀ s, ∃ t j, 0 < D t s j) {A : ℝ}
    (hA : 0 < A) :
    ∃ p : T → J → ℝ, Feas K p ∧ (∀ s, 0 < WD D p s) ∧
      ∀ v : T → J → ℝ, Feas K v → (∀ s, 0 < WD D v s) → Phi θ c π D A v ≤ Phi θ c π D A p := by
  have hc : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  set r : T → J → ℝ := fun _ j => K j / Fintype.card T with hr
  have hrpos : ∀ t j, 0 < r t j := fun t j => div_pos (hK j) hc
  have hrf : Feas K r := by
    refine ⟨fun t j => (hrpos t j).le, fun j => le_of_eq ?_⟩
    simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hrW : ∀ s, 0 < WD D r s := fun s => by
    obtain ⟨t, j, hj⟩ := hcov s
    exact Finset.sum_pos' (fun x _ => wealth_nonneg (hD x) (fun k => (hrpos x k).le) s)
      ⟨t, Finset.mem_univ t, Finset.sum_pos' (fun k _ => mul_nonneg (hD t s k) (hrpos t k).le)
        ⟨j, Finset.mem_univ j, mul_pos hj (hrpos t j)⟩⟩
  set E := Phi θ c π D A r with hE
  have hWc : ∀ s, Continuous fun p : T → J → ℝ => WD D p s := fun s => by
    unfold WD W; fun_prop
  set L := Real.log (Md D K) with hL
  set C : Set (T → J → ℝ) := {p | Feas K p ∧ ∀ s, flr π L A E s ≤ WD D p s} with hC
  have hcl : IsClosed C := by
    have hCeq : C = ((⋂ t, ⋂ j, {p : T → J → ℝ | 0 ≤ p t j}) ∩
        ⋂ j, {p : T → J → ℝ | ∑ t, p t j ≤ K j}) ∩
        ⋂ s, {p : T → J → ℝ | flr π L A E s ≤ WD D p s} := by
      ext p
      simp only [hC, Feas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hCeq]
    exact ((isClosed_iInter fun t => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun s => isClosed_le continuous_const (hWc s))
  have hcpt : IsCompact C := by
    refine (isCompact_univ_pi fun _ : T => isCompact_univ_pi fun j : J =>
      isCompact_Icc (a := (0 : ℝ)) (b := K j)).of_isClosed_subset hcl fun p hp => ?_
    exact Set.mem_univ_pi.2 fun t => Set.mem_univ_pi.2 fun j => ⟨hp.1.1 t j, unit_le hp.1 t j⟩
  have hpos : ∀ p ∈ C, ∀ s, 0 < WD D p s := fun p hp s =>
    lt_of_lt_of_le (Real.exp_pos _) (hp.2 s)
  have hmem : r ∈ C := ⟨hrf, wealth_floor hθ hc0 hK hπ hπ1 hD hA hrf hrW le_rfl⟩
  have hcont : ContinuousOn (Phi θ c π D A) C := by
    have h1 : ContinuousOn (fun p : T → J → ℝ => A * ∑ s, π s * Real.log (WD D p s)) C :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun s _ => continuousOn_const.mul
        ((hWc s).continuousOn.log fun p hp => (hpos p hp s).ne'))
    have h2 : Continuous (fun p : T → J → ℝ => ∑ j, (c j * (∑ t, p t j) +
        (∑ t, p t j) ^ 2 / (2 * θ j))) := by
      fun_prop
    exact h1.sub h2.continuousOn
  obtain ⟨p, hpC, hmax⟩ := hcpt.exists_isMaxOn ⟨r, hmem⟩ hcont
  refine ⟨p, hpC.1, hpos p hpC, fun v hv hW => ?_⟩
  by_cases hge : E ≤ Phi θ c π D A v
  · exact hmax ⟨hv, wealth_floor hθ hc0 hK hπ hπ1 hD hA hv hW hge⟩
  · push Not at hge
    exact le_trans hge.le (hmax hmem)

/-- Marginal values along a direction. -/
theorem mr_dot (π : Sx → ℝ) (D : T → Sx → J → ℝ) (A : ℝ) (w : Sx → ℝ) (x : T → J → ℝ) :
    ∑ j, ∑ t, mr π D A w t j * x t j = A * ∑ s, π s * (WD D x s / w s) := by
  have e : ∀ j t, mr π D A w t j * x t j
      = ∑ s, A * (π s * (D t s j * x t j) / w s) := fun j t => by
    unfold mr
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e]
  have e2 : ∀ s, A * (π s * (WD D x s / w s))
      = ∑ j, ∑ t, A * (π s * (D t s j * x t j) / w s) := fun s => by
    unfold WD W
    rw [Finset.sum_comm (s := (Finset.univ : Finset J)), Finset.sum_div, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.mul_sum]
  simp only [e2]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Sx))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- (i) The variational inequality. -/
theorem planner_vi {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Sx → ℝ} {D : T → Sx → J → ℝ}
    (hD : ∀ t s j, 0 ≤ D t s j) {A : ℝ} {u : T → J → ℝ} (hf : Feas K u)
    (hW : ∀ s, 0 < WD D u s)
    (hopt : ∀ v : T → J → ℝ, Feas K v → (∀ s, 0 < WD D v s) →
      Phi θ c π D A v ≤ Phi θ c π D A u) {v : T → J → ℝ} (hv : Feas K v) :
    ∑ j, ∑ t, (mr π D A (WD D u) t j - (c j + (∑ k, u k j) / θ j)) * (v t j - u t j) ≤ 0 := by
  set X : J → ℝ := fun j => ∑ t, u t j with hX
  set Dl : J → ℝ := fun j => ∑ t, (v t j - u t j) with hDl
  set d : Sx → ℝ := fun s => WD D v s - WD D u s with hd
  set p : ℝ → T → J → ℝ := fun x t j => u t j + x * (v t j - u t j) with hp
  have hWp : ∀ x s, WD D (p x) s = WD D u s + x * d s := fun x s => WD_seg D u v x s
  have hXp : ∀ x j, ∑ t, p x t j = X j + x * Dl j := fun x j => by
    simp only [hp, hX, hDl, Finset.sum_add_distrib, ← Finset.mul_sum]
  set g : ℝ → ℝ := fun x => A * (∑ s, π s * Real.log (WD D u s + x * d s))
    - ∑ j, (c j * (X j + x * Dl j) + (X j + x * Dl j) ^ 2 / (2 * θ j)) with hgdef
  have hg : ∀ x, Phi θ c π D A (p x) = g x := fun x => by
    simp only [Phi, costs, hWp, hXp, hgdef]
  have hg0 : g 0 = Phi θ c π D A u := by
    simp only [hgdef, zero_mul, add_zero, Phi, costs, hX]
  have hder : HasDerivAt g (A * (∑ s, π s * (d s / WD D u s))
      - ∑ j, (c j * Dl j + X j * Dl j / θ j)) 0 := by
    refine HasDerivAt.sub (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun s _ => ?_))
      (HasDerivAt.fun_sum fun j _ => ?_)
    · have h1 : HasDerivAt (fun x : ℝ => WD D u s + x * d s) (d s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d s)).const_add (WD D u s)
      have h2 := (h1.log (by simp only [zero_mul, add_zero]; exact (hW s).ne')).const_mul (π s)
      simp only [zero_mul, add_zero] at h2
      exact h2
    · have h1 : HasDerivAt (fun x : ℝ => X j + x * Dl j) (Dl j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Dl j)).const_add (X j)
      have h2 := (h1.const_mul (c j)).add ((h1.pow 2).div_const (2 * θ j))
      have h3 := (hθ j).ne'
      have e0 : c j * Dl j + X j * Dl j / θ j
          = c j * Dl j + ((2 : ℕ) : ℝ) * (X j + 0 * Dl j) ^ (2 - 1) * Dl j / (2 * θ j) := by
        norm_num
        field_simp
      rw [e0]
      exact h2
  have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x ≤ g 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    have hx0 := hx.1.le
    have hx1 : 0 < 1 - x := sub_pos.2 hx.2
    rw [← hg, hg0]
    refine hopt (p x) ⟨fun t j => ?_, fun j => ?_⟩ fun s => ?_
    · have e : p x t j = (1 - x) * u t j + x * v t j := by simp only [hp]; ring
      rw [e]
      exact add_nonneg (mul_nonneg hx1.le (hf.1 t j)) (mul_nonneg hx0 (hv.1 t j))
    · have e : ∑ t, p x t j = (1 - x) * ∑ t, u t j + x * ∑ t, v t j := by
        rw [hXp]; simp only [hX, hDl, Finset.sum_sub_distrib]; ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left (hf.2 j) hx1.le
      have a2 := mul_le_mul_of_nonneg_left (hv.2 j) hx0
      linarith
    · have e : WD D (p x) s = (1 - x) * WD D u s + x * WD D v s := by
        rw [hWp]; simp only [hd]; ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos hx1 (hW s))
        (mul_nonneg hx0 (WD_nonneg hD hv.1 s))
  have hD0 := IncompleteMarketsExistence.deriv_nonpos g _ hder hle
  have hdl : ∀ s, WD D (fun t j => v t j - u t j) s = d s := fun s => by
    simp only [hd]
    unfold WD W
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ j, ∑ t, (mr π D A (WD D u) t j - (c j + X j / θ j)) * (v t j - u t j)
      = A * (∑ s, π s * (d s / WD D u s)) - ∑ j, (c j * Dl j + X j * Dl j / θ j) := by
    have e5 := mr_dot π D A (WD D u) fun t j => v t j - u t j
    simp only [hdl] at e5
    rw [← e5, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, hDl, ← Finset.mul_sum]
    ring
  rw [e4]; exact hD0

/-- Mixtures. -/
def IsMix (a : T → J → ℝ) : Prop := (∀ t j, 0 ≤ a t j) ∧ ∀ j, ∑ t, a t j = 1

/-- Equilibrium with anticipated designs. -/
structure AEq (θ K c : J → ℝ) (π : Sx → ℝ) (D : T → Sx → J → ℝ) (A : ℝ) (q X : J → ℝ)
    (a : T → J → ℝ) : Prop where
  price_pos : ∀ j, 0 < q j
  mixture : IsMix a
  kelly : Kelly π (mix D a) A q X
  clears : ∀ j, X j = supplyC (θ j) (K j) (c j) (q j)
  design : ∀ t j, mr π D A (W (mix D a) X) t j ≤ q j

theorem resv_mix (π : Sx → ℝ) (D : T → Sx → J → ℝ) (A : ℝ) (a : T → J → ℝ) (X : J → ℝ) (j : J) :
    resv π (mix D a) A X j = ∑ t, a t j * mr π D A (W (mix D a) X) t j := by
  have e : ∀ t, a t j * mr π D A (W (mix D a) X) t j
      = A * ∑ s, π s * (a t j * D t s j) / W (mix D a) X s := fun t => by
    unfold mr
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold resv
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold mix
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- (ii) Existence. -/
theorem exists_eq [Nonempty T] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1)
    {D : T → Sx → J → ℝ} (hD : ∀ t s j, 0 ≤ D t s j) (hcov : ∀ s, ∃ t j, 0 < D t s j)
    (hpay : ∀ t j, ∃ s, 0 < D t s j) {A : ℝ} (hA : 0 < A) :
    ∃ q X a, AEq θ K c π D A q X a := by
  obtain ⟨u, hf, hW, hopt⟩ := planner (θ := θ) (c := c) hθ hc0 hK hπ hπ1 hD hcov hA
  have hmr : ∀ t j, 0 < mr π D A (WD D u) t j := fun t j => by
    obtain ⟨s, hs⟩ := hpay t j
    exact mul_pos hA (Finset.sum_pos' (fun x _ =>
      div_nonneg (mul_nonneg (hπ x).le (hD t x j)) (hW x).le)
      ⟨s, Finset.mem_univ s, div_pos (mul_pos (hπ s) hs) (hW s)⟩)
  have hcol : ∀ j, ∃ q, 0 < q ∧ (∀ t, mr π D A (WD D u) t j ≤ q) ∧
      (∀ t, 0 < u t j → mr π D A (WD D u) t j = q) ∧
      ∑ t, u t j = supplyC (θ j) (K j) (c j) q := by
    intro j
    refine column (hθ j) (hK j) (fun t => hmr t j) (fun t => hf.1 t j) (hf.2 j)
      fun y hy hyK => ?_
    have hv : Feas K (fun t k => if k = j then y t else u t k) := by
      refine ⟨fun t k => ?_, fun k => ?_⟩
      · by_cases hk : k = j
        · simp only [hk, ite_true]; exact hy t
        · simp only [hk, ite_false]; exact hf.1 t k
      · by_cases hk : k = j
        · subst hk; simpa using hyK
        · simp only [hk, ite_false]; exact hf.2 k
    have h1 := planner_vi hθ hD hf hW hopt hv
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk
      exact Finset.sum_eq_zero fun t _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  choose q hq0 hqle hqeq hqcl using hcol
  have hcard : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  set X : J → ℝ := fun j => ∑ t, u t j with hX
  have hX0 : ∀ j, 0 ≤ X j := fun j => Finset.sum_nonneg fun t _ => hf.1 t j
  set a : T → J → ℝ := fun t j => if X j = 0 then 1 / Fintype.card T else u t j / X j with ha
  have hmixa : IsMix a := by
    refine ⟨fun t j => ?_, fun j => ?_⟩
    · simp only [ha]
      split_ifs
      · exact (one_div_pos.2 hcard).le
      · exact div_nonneg (hf.1 t j) (hX0 j)
    · by_cases h : X j = 0
      · simp only [ha, h, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      · simp only [ha, h, ite_false, ← Finset.sum_div]
        exact div_self h
  have haX : ∀ t j, a t j * X j = u t j := fun t j => by
    by_cases h : X j = 0
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hf.1 t j).1 h t (Finset.mem_univ t)
      rw [h, mul_zero, h1]
    · simp only [ha, h, ite_false]
      exact div_mul_cancel₀ _ h
  have hWX : ∀ s, W (mix D a) X s = WD D u s := fun s => by
    unfold W mix WD W
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← haX t j]; ring
  have hWX' : W (mix D a) X = WD D u := funext hWX
  have hbud : ∑ j, q j * X j = A := by
    have h1 := mr_dot π D A (WD D u) u
    have h2 : ∀ s, π s * (WD D u s / WD D u s) = π s := fun s => by
      rw [div_self (hW s).ne', mul_one]
    simp only [h2, hπ1, mul_one] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases eq_or_lt_of_le (hf.1 t j) with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
    · rw [hqeq j t h0]
  refine ⟨q, X, a, hq0, hmixa, ⟨hX0, hbud, fun s => by rw [hWX]; exact hW s, fun j => ?_,
    fun j hj => ?_⟩, hqcl, fun t j => by rw [hWX']; exact hqle j t⟩
  · rw [resv_mix, hWX']
    calc ∑ t, a t j * mr π D A (WD D u) t j ≤ ∑ t, a t j * q j :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hqle j t) (hmixa.1 t j)
      _ = q j := by rw [← Finset.sum_mul, hmixa.2 j, one_mul]
  · rw [resv_mix, hWX']
    calc ∑ t, a t j * mr π D A (WD D u) t j = ∑ t, a t j * q j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rcases eq_or_lt_of_le (hmixa.1 t j) with h0 | h0
          · rw [← h0, zero_mul, zero_mul]
          · rw [hqeq j t (by rw [← haX t j]; exact mul_pos h0 hj)]
      _ = q j := by rw [← Finset.sum_mul, hmixa.2 j, one_mul]

section properties
variable {θ K c : J → ℝ} {π : Sx → ℝ} {D : T → Sx → J → ℝ} {A : ℝ} {q X : J → ℝ}
  {a : T → J → ℝ}

/-- Any portfolio under any mixtures costs at least its value. -/
theorem value_bound (e : AEq θ K c π D A q X a) (hA : 0 < A) {b : T → J → ℝ} (hb : IsMix b)
    {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ∑ s, π s * (W (mix D b) v s / W (mix D a) X s) ≤ (∑ j, q j * v j) / A := by
  set w := W (mix D a) X with hw
  have h1 := mr_dot π D A w fun t j => b t j * v j
  have h2 : ∀ s, WD D (fun t j => b t j * v j) s = W (mix D b) v s := fun s => by
    unfold W mix WD W
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
  simp only [h2] at h1
  have h3 : ∑ j, ∑ t, mr π D A w t j * (b t j * v j) ≤ ∑ j, q j * v j := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ t, mr π D A w t j * (b t j * v j) ≤ ∑ t, q j * (b t j * v j) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (e.design t j)
            (mul_nonneg (hb.1 t j) (hv j))
      _ = q j * v j := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, hb.2 j, one_mul]
  rw [le_div_iff₀ hA, mul_comm]
  linarith

/-- (iii) No portfolio under other mixtures does better. -/
theorem no_design_better (e : AEq θ K c π D A q X a) (hA : 0 < A) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) {b : T → J → ℝ} (hb : IsMix b) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hWv : ∀ s, 0 < W (mix D b) v s) (hbud : ∑ j, q j * v j ≤ A) :
    EU π (mix D b) v ≤ EU π (mix D a) X := by
  have h1 : ∀ s, π s * Real.log (W (mix D b) v s) ≤ π s * Real.log (W (mix D a) X s)
      + (π s * (W (mix D b) v s / W (mix D a) X s) - π s) := by
    intro s
    have hl := Real.log_le_sub_one_of_pos (div_pos (hWv s) (e.kelly.wpos s))
    rw [Real.log_div (hWv s).ne' (e.kelly.wpos s).ne'] at hl
    have := mul_le_mul_of_nonneg_left hl (hπ s).le
    nlinarith
  have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h1 s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ1] at hs
  have h2 := value_bound e hA hb hv
  have h3 : (∑ j, q j * v j) / A ≤ 1 := by rw [div_le_one hA]; exact hbud
  unfold EU; linarith

/-- (iv) Proportional owners agree on the mixtures. -/
theorem unanimous (e : AEq θ K c π D A q X a) (hA : 0 < A) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) {b : T → J → ℝ} (hb : IsMix b) (hWb : ∀ s, 0 < W (mix D b) X s)
    {k : ℝ} (hk : 0 < k) :
    EU π (mix D b) (fun j => k * X j) ≤ EU π (mix D a) (fun j => k * X j) := by
  have hsc : ∀ R : Sx → J → ℝ, (∀ s, 0 < W R X s) →
      EU π R (fun j => k * X j) = Real.log k + EU π R X := fun R hR => by
    have h1 : ∀ s, W R (fun j => k * X j) s = k * W R X s := fun s => by
      unfold W
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold EU
    have h2 : ∀ s, π s * Real.log (W R (fun j => k * X j) s)
        = π s * Real.log k + π s * Real.log (W R X s) := fun s => by
      rw [h1, Real.log_mul hk.ne' (hR s).ne']; ring
    simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
  rw [hsc _ hWb, hsc _ e.kelly.wpos]
  have := no_design_better e hA hπ hπ1 hb e.kelly.nonneg hWb e.kelly.budget.le
  linarith

/-- (v) Uniqueness of state wealth, capacities and the prices of financed projects. -/
theorem wealth_unique (hθ : ∀ j, 0 < θ j) (hA : 0 < A) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) {q' X' : J → ℝ} {a' : T → J → ℝ} (e : AEq θ K c π D A q X a)
    (e' : AEq θ K c π D A q' X' a') :
    (∀ s, W (mix D a) X s = W (mix D a') X' s) ∧ (∀ j, X j = X' j) ∧
      ∀ j, 0 < X j → q j = q' j := by
  have hj0 : ∀ j, 0 ≤ (X j - X' j) * (q j - q' j) := fun j => by
    rw [e.clears j, e'.clears j]; exact supplyC_mono (hθ j)
  have hE : ∑ j, (X j - X' j) * (q j - q' j)
      = 2 * A - (∑ j, q j * X' j) - (∑ j, q' j * X j) := by
    have e0 : ∀ j, (X j - X' j) * (q j - q' j)
        = q j * X j + q' j * X' j - q j * X' j - q' j * X j := fun j => by ring
    simp only [e0, Finset.sum_sub_distrib, Finset.sum_add_distrib, e.kelly.budget,
      e'.kelly.budget]
    ring
  have b1 := value_bound e hA e'.mixture e'.kelly.nonneg
  have b2 := value_bound e' hA e.mixture e.kelly.nonneg
  set w := W (mix D a) X with hw
  set w' := W (mix D a') X' with hw'
  have hw0 : ∀ s, 0 < w s := e.kelly.wpos
  have hw0' : ∀ s, 0 < w' s := e'.kelly.wpos
  have hid : ∀ s, π s * (w' s / w s) + π s * (w s / w' s) - 2 * π s
      = π s * (w' s - w s) ^ 2 / (w s * w' s) := fun s => by
    have := (hw0 s).ne'; have := (hw0' s).ne'
    field_simp; ring
  have ht0 : ∀ s, 0 ≤ π s * (w' s - w s) ^ 2 / (w s * w' s) := fun s =>
    div_nonneg (mul_nonneg (hπ s).le (sq_nonneg _)) (mul_pos (hw0 s) (hw0' s)).le
  have hsum : ∑ s, π s * (w' s - w s) ^ 2 / (w s * w' s)
      ≤ ((∑ j, q j * X' j) + ∑ j, q' j * X j) / A - 2 := by
    simp only [← hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hπ1]
    rw [add_div]
    linarith
  have hnn := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => ht0 s
  have hjs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hj0 j
  have hup : ((∑ j, q j * X' j) + ∑ j, q' j * X j) / A - 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hA]
    linarith
  have hz : ∑ s, π s * (w' s - w s) ^ 2 / (w s * w' s) = 0 := le_antisymm (by linarith) hnn
  have hWeq : ∀ s, w s = w' s := fun s => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => ht0 s).1 hz s (Finset.mem_univ s)
    rcases div_eq_zero_iff.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (hπ s).ne'
      · have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
        linarith
    · exact absurd h2 (mul_pos (hw0 s) (hw0' s)).ne'
  have hlow : 2 ≤ ((∑ j, q j * X' j) + ∑ j, q' j * X j) / A := by linarith
  have hjz : ∑ j, (X j - X' j) * (q j - q' j) = 0 := by
    rw [le_div_iff₀ hA] at hlow
    exact le_antisymm (by rw [hE]; linarith) hjs
  have hX : ∀ j, X j = X' j := fun j => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hj0 k).1 hjz j (Finset.mem_univ j)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · rw [e.clears j, e'.clears j, show q j = q' j by linarith]
  have hwf : w = w' := funext hWeq
  -- a financed project's price equals the best design value, which depends only on wealth
  have hone : ∀ {q1 q2 X1 X2 : J → ℝ} {a1 a2 : T → J → ℝ}, AEq θ K c π D A q1 X1 a1 →
      AEq θ K c π D A q2 X2 a2 → W (mix D a1) X1 = W (mix D a2) X2 → ∀ j, 0 < X1 j →
        q1 j ≤ q2 j := by
    intro q1 q2 X1 X2 a1 a2 f1 f2 hWW j hj
    rw [← f1.kelly.foc_eq j hj, resv_mix, hWW]
    calc ∑ t, a1 t j * mr π D A (W (mix D a2) X2) t j ≤ ∑ t, a1 t j * q2 j :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (f2.design t j)
            (f1.mixture.1 t j)
      _ = q2 j := by rw [← Finset.sum_mul, f1.mixture.2 j, one_mul]
  exact ⟨hWeq, hX, fun j hj => le_antisymm (hone e e' hwf j hj)
    (hone e' e hwf.symm j (by rw [← hX j]; exact hj))⟩

end properties

end AnticipatedControl

end

#print axioms AnticipatedControl.planner
#print axioms AnticipatedControl.mr_dot
#print axioms AnticipatedControl.planner_vi
#print axioms AnticipatedControl.exists_eq
#print axioms AnticipatedControl.no_design_better
#print axioms AnticipatedControl.unanimous
#print axioms AnticipatedControl.wealth_unique

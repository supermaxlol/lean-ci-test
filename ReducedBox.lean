import ReducedGraph

/-! Stage 800 (draft, part 3): the reduced date equilibrium is continuous in `(y, S)` (G1).

On a parameter box `lo ≤ (y, S) ≤ hi` with `lo > 0`, every equilibrium lies in an explicit outcome box
(weights, prices and holdings bounded above and below, `ReducedContinuity`). Within that box `IsEq` is a
closed condition (`ReducedGraph.cond_iff`), so the equilibrium set is compact; its image under `Red` is the
graph of `red`, which is therefore closed with values in a compact set. Hence `red` is continuous on the
box (`red_contOn_box`), and on all of `{y > 0, S > 0}` (`reduced_cont`). -/
noncomputable section
open scoped BigOperators
open Set Finset Topology
open scoped Classical

namespace ReducedBox
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop MultiIssueUnique ReducedContinuity
  EquilibriumContinuity NegishiHetero ReducedGraph

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Price ceiling at savings ceiling `Sh`. -/
def qhi (θ K c : J → ℝ) (Sh : Hh → ℝ) (j : J) : ℝ := max (c j + K j / θ j) ((∑ h, Sh h) / K j)

/-- A common price bound. -/
def Qb (θ K c : J → ℝ) (Sh : Hh → ℝ) : ℝ := ∑ j, max (qhi θ K c Sh j) 0

/-- The smallest expected payoff of an issue for household `h`. -/
def rmin [Nonempty J] (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (h : Hh) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => ∑ s, π h s * R s j)

/-- Price floor. -/
def qlo [Nonempty Hh] (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (K : J → ℝ) (lo hi : (Hh → ℝ) × (Hh → ℝ))
    (j : J) : ℝ :=
  lo.2 (Classical.arbitrary Hh) *
    ∑ s, π (Classical.arbitrary Hh) s * R s j / (Wb R K s + hi.1 (Classical.arbitrary Hh))

/-- Lower corner of the outcome box. -/
def xlo [Nonempty Hh] (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (K : J → ℝ) (lo hi : (Hh → ℝ) × (Hh → ℝ)) :
    (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ) :=
  (lo.2, qlo π R K lo hi, 0)

/-- Upper corner of the outcome box. -/
def xhi [Nonempty J] (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (hi : (Hh → ℝ) × (Hh → ℝ)) :
    (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ) :=
  (fun h => Qb θ K c hi.2 * (∑ s, Wb R K s + hi.1 h) / rmin π R h, qhi θ K c hi.2, fun _ => K)

omit [Fintype J] [Fintype Hh] in
theorem pay_pos {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j)
    (hpay : ∀ j, ∃ s, 0 < R s j) (h : Hh) (j : J) : 0 < ∑ s, π h s * R s j := by
  obtain ⟨s0, hs0⟩ := hpay j
  exact Finset.sum_pos' (fun s _ => mul_nonneg (hπ h s).le (hR s j)) ⟨s0, mem_univ _, mul_pos (hπ h s0) hs0⟩

omit [Fintype Hh] in
theorem rmin_pos [Nonempty J] {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) (h : Hh) : 0 < rmin π R h := by
  unfold rmin
  rw [Finset.lt_inf'_iff]
  exact fun j _ => pay_pos hπ hR hpay h j

omit [Fintype Hh] in
theorem rmin_le [Nonempty J] (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (h : Hh) (j : J) :
    rmin π R h ≤ ∑ s, π h s * R s j :=
  Finset.inf'_le _ (mem_univ j)

omit [Fintype Sx] in
theorem Wb_nonneg {K : J → ℝ} (hK : ∀ j, 0 ≤ K j) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (s : Sx) :
    0 ≤ Wb R K s := by
  unfold Wb
  exact sum_nonneg fun j _ => mul_nonneg (hR s j) (hK j)

theorem Qb_nonneg (θ K c : J → ℝ) (Sh : Hh → ℝ) : 0 ≤ Qb θ K c Sh :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem le_Qb (θ K c : J → ℝ) (Sh : Hh → ℝ) (j : J) : qhi θ K c Sh j ≤ Qb θ K c Sh :=
  (le_max_left _ 0).trans
    (single_le_sum (f := fun j => max (qhi θ K c Sh j) 0) (fun _ _ => le_max_right _ _) (mem_univ j))

omit [Fintype Hh] in
theorem qlo_pos [Nonempty Hh] {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {K : J → ℝ} (hK : ∀ j, 0 < K j)
    {lo hi : (Hh → ℝ) × (Hh → ℝ)} (hlo2 : ∀ h, 0 < lo.2 h) (hhi : ∀ h, 0 < hi.1 h) (j : J) :
    0 < qlo π R K lo hi j := by
  unfold qlo
  refine mul_pos (hlo2 _) ?_
  obtain ⟨s0, hs0⟩ := hpay j
  have hd : ∀ s, 0 < Wb R K s + hi.1 (Classical.arbitrary Hh) := fun s => by
    linarith [Wb_nonneg (fun j => (hK j).le) hR s, hhi (Classical.arbitrary Hh)]
  exact Finset.sum_pos' (fun s _ => div_nonneg (mul_nonneg (hπ _ s).le (hR s j)) (hd s).le)
    ⟨s0, mem_univ _, div_pos (mul_pos (hπ _ s0) hs0) (hd s0)⟩

/-- Every equilibrium at a parameter in the box lies in the outcome box. -/
theorem eq_mem_box [Nonempty Sx] [Nonempty J] [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j)
    {lo hi τ : (Hh → ℝ) × (Hh → ℝ)} (hlo1 : ∀ h, 0 < lo.1 h) (hlo2 : ∀ h, 0 < lo.2 h)
    (hτ : τ ∈ Icc lo hi) {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hx : IsEq θ K c π R τ.1 τ.2 x) :
    x ∈ Icc (xlo π R K lo hi) (xhi θ K c π R hi) := by
  have hl1 : ∀ h, lo.1 h ≤ τ.1 h := fun h => (Prod.le_def.1 hτ.1).1 h
  have hl2 : ∀ h, lo.2 h ≤ τ.2 h := fun h => (Prod.le_def.1 hτ.1).2 h
  have hh1 : ∀ h, τ.1 h ≤ hi.1 h := fun h => (Prod.le_def.1 hτ.2).1 h
  have hh2 : ∀ h, τ.2 h ≤ hi.2 h := fun h => (Prod.le_def.1 hτ.2).2 h
  have hy : ∀ h, 0 < τ.1 h := fun h => (hlo1 h).trans_le (hl1 h)
  have hS : ∀ h, 0 < τ.2 h := fun h => (hlo2 h).trans_le (hl2 h)
  have hWb : ∀ s, 0 ≤ Wb R K s := fun s => Wb_nonneg (fun j => (hK j).le) hR s
  have hq : ∀ j, x.2.1 j ≤ qhi θ K c hi.2 j := by
    intro j
    refine (price_upper hθ hK hx j).trans (max_le_max le_rfl ?_)
    exact div_le_div_of_nonneg_right (sum_le_sum fun h _ => hh2 h) (hK j).le
  have hql : ∀ j, qlo π R K lo hi j ≤ x.2.1 j := by
    intro j
    obtain ⟨h0, hh0⟩ : ∃ h0, h0 = Classical.arbitrary Hh := ⟨_, rfl⟩
    refine le_trans ?_ (price_lower hπ hπ1 hR hy hx h0 j)
    unfold qlo
    rw [← hh0]
    refine mul_le_mul (hl2 h0) (sum_le_sum fun s _ => ?_) (sum_nonneg fun s _ => ?_) (hS h0).le
    · exact div_le_div_of_nonneg_left (mul_nonneg (hπ h0 s).le (hR s j)) (by linarith [hWb s, hy h0])
        (by linarith [hh1 h0])
    · exact div_nonneg (mul_nonneg (hπ h0 s).le (hR s j)) (by linarith [hWb s, hy h0, hh1 h0])
  have hwl : ∀ h, lo.2 h ≤ x.1 h := fun h => (hl2 h).trans (weight_ge hπ hπ1 hR hy hx h).1
  have hwu : ∀ h, x.1 h ≤ Qb θ K c hi.2 * (∑ s, Wb R K s + hi.1 h) / rmin π R h := by
    intro h
    refine (weight_upper hπ hπ1 hR hy hx h (fun j => (hq j).trans (le_Qb θ K c hi.2 j))
      (rmin_pos hπ hR hpay h) (fun j => rmin_le π R h j) (hS h)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hh1 h]) (Qb_nonneg θ K c hi.2)) (rmin_pos hπ hR hpay h).le
  obtain ⟨-, ⟨hu, hKu⟩, -⟩ := hx
  have huu : ∀ h j, x.2.2 h j ≤ K j := fun h j =>
    (single_le_sum (f := fun h => x.2.2 h j) (fun h _ => hu h j) (mem_univ h)).trans (hKu j)
  exact ⟨Prod.le_def.2 ⟨fun h => hwl h, Prod.le_def.2 ⟨fun j => hql j, fun h j => hu h j⟩⟩,
    Prod.le_def.2 ⟨fun h => hwu h, Prod.le_def.2 ⟨fun j => hq j, fun h j => huu h j⟩⟩⟩

/-- Existence inside the box (749 + the bounds). -/
theorem exists_box [Nonempty Sx] [Nonempty J] [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j)
    {lo hi τ : (Hh → ℝ) × (Hh → ℝ)} (hlo1 : ∀ h, 0 < lo.1 h) (hlo2 : ∀ h, 0 < lo.2 h)
    (hτ : τ ∈ Icc lo hi) :
    ∃ x ∈ Icc (xlo π R K lo hi) (xhi θ K c π R hi), IsEq θ K c π R τ.1 τ.2 x := by
  have hy : ∀ h, 0 < τ.1 h := fun h => (hlo1 h).trans_le ((Prod.le_def.1 hτ.1).1 h)
  have hS : ∀ h, 0 < τ.2 h := fun h => (hlo2 h).trans_le ((Prod.le_def.1 hτ.1).2 h)
  obtain ⟨w, q, u, hw, hF, hq, hle, heq, hcl, hb⟩ := a3_hetero hθ hK hπ hπ1 hR hpay hy hS
  have hx : IsEq θ K c π R τ.1 τ.2 (w, q, u) := ⟨hw, hF, hq, hle, heq, hcl, hb⟩
  exact ⟨_, eq_mem_box hθ hK hπ hπ1 hR hpay hlo1 hlo2 hτ hx, hx⟩

/-- Points of the outcome box have positive weights and prices and nonnegative holdings. -/
theorem box_pos [Nonempty Hh] {θ K c : J → ℝ} (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j)
    [Nonempty J] {lo hi : (Hh → ℝ) × (Hh → ℝ)} (hlo2 : ∀ h, 0 < lo.2 h) (hhi : ∀ h, 0 < hi.1 h)
    {x : (Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)} (hp : x ∈ Icc (xlo π R K lo hi) (xhi θ K c π R hi)) :
    (∀ h, 0 < x.1 h) ∧ (∀ j, 0 < x.2.1 j) ∧ ∀ h j, 0 ≤ x.2.2 h j := by
  have h1 := Prod.le_def.1 hp.1
  have h2 := Prod.le_def.1 h1.2
  exact ⟨fun h => (hlo2 h).trans_le (h1.1 h),
    fun j => (qlo_pos hπ hR hpay hK hlo2 hhi j).trans_le (h2.1 j), fun h j => h2.2 h j⟩

/-- The joint parameter–outcome box. -/
def Bx [Nonempty Hh] [Nonempty J] (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ)
    (lo hi : (Hh → ℝ) × (Hh → ℝ)) :
    Set (((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) :=
  Icc (lo, xlo π R K lo hi) (hi, xhi θ K c π R hi)

/-- The equilibrium set inside the box. -/
def Eb [Nonempty Hh] [Nonempty J] (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ)
    (lo hi : (Hh → ℝ) × (Hh → ℝ)) :
    Set (((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) :=
  {p | p ∈ Bx θ K c π R lo hi ∧ Cond θ K c π R p}

/-- The equilibrium set inside the box is compact. -/
theorem Eb_compact [Nonempty Hh] [Nonempty J] (θ K c : J → ℝ) (π : Hh → Sx → ℝ) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) {lo hi : (Hh → ℝ) × (Hh → ℝ)} (hlo1 : ∀ h, 0 < lo.1 h) :
    IsCompact (Eb θ K c π R lo hi) := by
  have hs : IsClosed (Bx θ K c π R lo hi) := isClosed_Icc
  have pos : ∀ p ∈ Bx θ K c π R lo hi, (∀ h, 0 < p.1.1 h) ∧ ∀ h j, 0 ≤ p.2.2.2 h j := by
    intro p hp
    have a := Prod.le_def.1 hp.1
    have b := Prod.le_def.1 a.1
    have c' := Prod.le_def.1 (Prod.le_def.1 a.2).2
    exact ⟨fun h => (hlo1 h).trans_le (b.1 h), fun h j => c'.2 h j⟩
  have c3 := closed_on hs (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
    (f := fun (i : Hh × J) (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) =>
      p.2.2.1 i.2 - resvY (π i.1) R (p.2.1 i.1) (p.1.1 i.1) (p.2.2.2 i.1) i.2)
    (fun i => by exact ContinuousOn.sub (by fun_prop) (resv_contOn hR pos i.1 i.2))
  have c4 := closed_on c3 (isClosed_singleton : IsClosed ({0} : Set ℝ))
    (f := fun (i : Hh × J) (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) =>
      p.2.2.2 i.1 i.2 * (p.2.2.1 i.2 - resvY (π i.1) R (p.2.1 i.1) (p.1.1 i.1) (p.2.2.2 i.1) i.2))
    (fun i => by
      exact ContinuousOn.mul (by fun_prop)
        (ContinuousOn.sub (by fun_prop) (resv_contOn hR (fun p hp => pos p hp.1) i.1 i.2)))
  have c1 := closed_on c4 (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
    (f := fun (i : Hh × J) (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) =>
      p.2.2.2 i.1 i.2) (fun i => by fun_prop)
  have c2 := closed_on c1 (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
    (f := fun (j : J) (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) =>
      K j - ∑ h, p.2.2.2 h j) (fun j => by fun_prop)
  have c5 := closed_on c2 (isClosed_singleton : IsClosed ({0} : Set ℝ))
    (f := fun (j : J) (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) =>
      ∑ h, p.2.2.2 h j - supplyC (θ j) (K j) (c j) (p.2.2.1 j))
    (fun j => by unfold supplyC; fun_prop)
  have c6 := closed_on c5 (isClosed_singleton : IsClosed ({0} : Set ℝ))
    (f := fun (h : Hh) (p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ))) =>
      ∑ j, p.2.2.1 j * p.2.2.2 h j - p.1.2 h) (fun h => by fun_prop)
  have hc : IsClosed (Eb θ K c π R lo hi) := by
    convert c6 using 1
    ext p
    simp only [Eb, Cond, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  exact (isCompact_Icc : IsCompact (Bx θ K c π R lo hi)).of_isClosed_subset hc fun p hp => hp.1

/-- (iii)–(iv) on a box: the reduced equilibrium is continuous on `Icc lo hi`. -/
theorem red_contOn_box [Nonempty Sx] [Nonempty J] [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j)
    {lo hi : (Hh → ℝ) × (Hh → ℝ)} (hlo1 : ∀ h, 0 < lo.1 h) (hlo2 : ∀ h, 0 < lo.2 h)
    (hhi : ∀ h, 0 < hi.1 h) :
    ContinuousOn (red θ K c π R) (Icc lo hi) := by
  have hy : ∀ τ : Icc lo hi, ∀ h, 0 < (τ : (Hh → ℝ) × (Hh → ℝ)).1 h :=
    fun τ h => (hlo1 h).trans_le ((Prod.le_def.1 τ.2.1).1 h)
  have hS : ∀ τ : Icc lo hi, ∀ h, 0 < (τ : (Hh → ℝ) × (Hh → ℝ)).2 h :=
    fun τ h => (hlo2 h).trans_le ((Prod.le_def.1 τ.2.1).2 h)
  have key : Continuous (fun τ : Icc lo hi => red θ K c π R τ) := by
    refine cont_of_unique
      (Eq := fun (τ : Icc lo hi) (z : (Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ)) =>
        ∃ x, ((τ : (Hh → ℝ) × (Hh → ℝ)), x) ∈ Eb θ K c π R lo hi ∧ Red R x = z)
      (f := fun τ : Icc lo hi => red θ K c π R τ)
      (K := Red R '' Icc (xlo π R K lo hi) (xhi θ K c π R hi)) ?_ ?_
      (isCompact_Icc.image (red_continuous R)) ?_
    · have hI : IsClosed ((fun p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)) =>
          (p.1, Red R p.2)) '' Eb θ K c π R lo hi) :=
        ((Eb_compact θ K c π hR hlo1).image
          (continuous_fst.prodMk ((red_continuous R).comp continuous_snd))).isClosed
      have e : {p : Icc lo hi × ((Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ)) |
            ∃ x, ((p.1 : (Hh → ℝ) × (Hh → ℝ)), x) ∈ Eb θ K c π R lo hi ∧ Red R x = p.2} =
          (fun p : Icc lo hi × ((Hh → ℝ) × (Hh → Sx → ℝ) × (J → ℝ)) =>
            ((p.1 : (Hh → ℝ) × (Hh → ℝ)), p.2)) ⁻¹'
          ((fun p : ((Hh → ℝ) × (Hh → ℝ)) × ((Hh → ℝ) × (J → ℝ) × (Hh → J → ℝ)) =>
            (p.1, Red R p.2)) '' Eb θ K c π R lo hi) := by
        ext ⟨τ, z⟩
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hx, hr⟩
          exact ⟨((τ : (Hh → ℝ) × (Hh → ℝ)), x), hx, rfl, hr⟩
        · rintro ⟨⟨a, b⟩, hq, ha, hb⟩
          subst ha
          exact ⟨b, hq, hb⟩
      rw [e]
      exact hI.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · intro τ z
      constructor
      · rintro ⟨x, ⟨hB, hC⟩, rfl⟩
        have hxb : x ∈ Icc (xlo π R K lo hi) (xhi θ K c π R hi) :=
          ⟨(Prod.le_def.1 hB.1).2, (Prod.le_def.1 hB.2).2⟩
        obtain ⟨hw, hq, -⟩ := box_pos hK hπ hR hpay hlo2 hhi hxb
        exact red_spec hθ hπ hR (hy τ) (hS τ)
          ((cond_iff (p := ((τ : (Hh → ℝ) × (Hh → ℝ)), x)) hw hq).1 hC)
      · rintro rfl
        obtain ⟨x, hxb, hx⟩ := exists_box hθ hK hπ hπ1 hR hpay hlo1 hlo2 τ.2
        obtain ⟨hw, hq, -⟩ := box_pos hK hπ hR hpay hlo2 hhi hxb
        exact ⟨x, ⟨⟨Prod.le_def.2 ⟨τ.2.1, hxb.1⟩, Prod.le_def.2 ⟨τ.2.2, hxb.2⟩⟩,
          (cond_iff (p := ((τ : (Hh → ℝ) × (Hh → ℝ)), x)) hw hq).2 hx⟩,
          red_spec hθ hπ hR (hy τ) (hS τ) hx⟩
    · intro τ
      obtain ⟨x, hxb, hx⟩ := exists_box hθ hK hπ hπ1 hR hpay hlo1 hlo2 τ.2
      exact ⟨x, hxb, red_spec hθ hπ hR (hy τ) (hS τ) hx⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact key

/-- (iv) G1: the reduced date equilibrium is continuous in reserve income and savings on `{y > 0, S > 0}`. -/
theorem reduced_cont [Nonempty Sx] [Nonempty J] [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) :
    ContinuousOn (red θ K c π R) {τ : (Hh → ℝ) × (Hh → ℝ) | (∀ h, 0 < τ.1 h) ∧ ∀ h, 0 < τ.2 h} := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt ?_
  have hc := red_contOn_box (c := c) hθ hK hπ hπ1 hR hpay
    (lo := (fun h => τ.1 h / 2, fun h => τ.2 h / 2)) (hi := (fun h => 2 * τ.1 h, fun h => 2 * τ.2 h))
    (fun h => by show 0 < τ.1 h / 2; linarith [hτ.1 h]) (fun h => by show 0 < τ.2 h / 2; linarith [hτ.2 h])
    (fun h => by show 0 < 2 * τ.1 h; linarith [hτ.1 h])
  refine hc.continuousAt ?_
  rw [Set.Icc_prod_eq, ← Set.pi_univ_Icc, ← Set.pi_univ_Icc]
  refine prod_mem_nhds (set_pi_mem_nhds Set.finite_univ fun h _ => Icc_mem_nhds ?_ ?_)
    (set_pi_mem_nhds Set.finite_univ fun h _ => Icc_mem_nhds ?_ ?_)
  · show τ.1 h / 2 < τ.1 h; linarith [hτ.1 h]
  · show τ.1 h < 2 * τ.1 h; linarith [hτ.1 h]
  · show τ.2 h / 2 < τ.2 h; linarith [hτ.2 h]
  · show τ.2 h < 2 * τ.2 h; linarith [hτ.2 h]

#print axioms ReducedBox.eq_mem_box
#print axioms ReducedBox.exists_box
#print axioms ReducedBox.box_pos
#print axioms ReducedBox.Eb_compact
#print axioms ReducedBox.red_contOn_box
#print axioms ReducedBox.reduced_cont

end ReducedBox

end

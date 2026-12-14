import SmallIssuanceModel
import CohortNormalForm

/-! Stage 578 (draft): uniqueness for small issuance in the stage-364 economy itself (Gap B, small issuance,
both bookkeeping links of stage 573 closed).

(1) `no_zero_near`: if the map has no zero at `e = 0` inside a compact set, it has none for small `e`. This
    removes any need to assume a solution exists at `e = 0`.
(2) Household-to-class merge. Sort the distinct patience values `bh h` increasingly (`Finset.orderIsoOfFin`),
    put `B j` = the `j`-th value, `pc j` = total weight of households with that patience, `nc j` = their number.
    `fiber`/`fiber_card` regroup household sums by class. `isFix_of_zero`, `zero_of_isFix`: a path solves
    stage 565's household system iff its vector is a zero of stage 570's class map `Φ`.
(3) `unique_small_household`: for any households (any patience `bh > 0`, any weights `π ≥ 0` with positive
    total), there is `ē > 0` such that for `0 ≤ e < ē` the household system has at most one solution on
    `0..N`. Proof: if `Φ(·, 0)` has a positive zero, stage 573; otherwise (1) with stage 573's box.
(4) `unique_small_issuance_economy`: in stage 364's economy (`γ > 1`, `g ≥ 0`, `0 ≤ σ ≤ 1`, `b > 0`,
    `x0 ≥ 0` not all zero) there is `c̄ > 0` such that for every issuance coefficient `c ∈ [0, c̄)` any two
    equilibria with positive prices have the same return path `rho (rr γ Q)` on `0..N`. Stage 569's normal
    form has `b̂, π̂` independent of `c` and `ē = (gσ/(1+g)/a)·c`, so (3) applies.

Status: PROVED (Lean-clean 2026-11-29, axioms propext/Classical.choice/Quot.sound). -/

noncomputable section
open Finset FrechetLink

namespace SmallIssuanceEconomy

/-! ## (1) No zero at `e = 0` implies none for small `e` -/
section Compact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

omit [NormedSpace ℝ E] in
theorem no_zero_near {Φ : E × ℝ → F} {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn Φ (K ×ˢ Set.Icc (0 : ℝ) 1)) (h0 : ∀ x ∈ K, Φ (x, 0) ≠ 0) :
    ∃ ε > 0, ∀ e, 0 ≤ e → e < ε → ∀ x ∈ K, Φ (x, e) ≠ 0 := by
  have hS : IsCompact (K ×ˢ Set.Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  have hcl : IsClosed ((K ×ˢ Set.Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}) :=
    hc.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
  have hC : IsCompact ((K ×ˢ Set.Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}) :=
    hS.of_isClosed_subset hcl Set.inter_subset_left
  have hpos : ∀ q ∈ (K ×ˢ Set.Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}, 0 < q.2 := by
    rintro ⟨x, e⟩ ⟨⟨hxK, he⟩, hz⟩
    rcases eq_or_lt_of_le he.1 with h | h
    · exfalso
      subst h
      exact h0 x hxK (by simpa using hz)
    · exact h
  have key : ∃ ε > 0, ∀ q ∈ (K ×ˢ Set.Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}, ε ≤ q.2 := by
    by_cases hne : ((K ×ˢ Set.Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0}).Nonempty
    · obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨q.2, hpos q hq, fun r hr => hmin hr⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ hne⟩
  obtain ⟨ε, hε, hC'⟩ := key
  refine ⟨min ε 1, lt_min hε one_pos, fun e he0 he x hxK hz => ?_⟩
  have heI : e ∈ Set.Icc (0 : ℝ) 1 := ⟨he0, (lt_of_lt_of_le he (min_le_right _ _)).le⟩
  have hm : (x, e) ∈ (K ×ˢ Set.Icc (0 : ℝ) 1) ∩ Φ ⁻¹' {0} := ⟨⟨hxK, heI⟩, by simpa using hz⟩
  have := hC' _ hm
  simp only at this
  linarith [min_le_left ε 1]

end Compact

/-! ## (2) Households to classes -/
section Classes

variable {H : Type*} [Fintype H] (bh : H → ℝ)

/-- The distinct patience values. -/
def Sv : Finset ℝ := (univ : Finset H).image bh

/-- Number of classes. -/
def mc : ℕ := (Sv bh).card

/-- Increasing enumeration of the classes. -/
def iso : Fin (mc bh) ≃o Sv bh := (Sv bh).orderIsoOfFin rfl

/-- Class `j`'s patience. -/
def Bc (j : ℕ) : ℝ := if h : j < mc bh then (iso bh ⟨j, h⟩).1 else 1

/-- The class of household `h`. -/
def idx (h : H) : ℕ := ((iso bh).symm ⟨bh h, mem_image_of_mem bh (mem_univ h)⟩ : ℕ)

/-- Total weight of class `j`. -/
def pc (w : H → ℝ) (j : ℕ) : ℝ := ∑ h ∈ univ.filter (fun h => idx bh h = j), w h

/-- Number of households in class `j`. -/
def nc (j : ℕ) : ℕ := (univ.filter (fun h => idx bh h = j)).card

theorem idx_lt (h : H) : idx bh h < mc bh :=
  ((iso bh).symm ⟨bh h, mem_image_of_mem bh (mem_univ h)⟩).isLt

theorem Bc_idx (h : H) : Bc bh (idx bh h) = bh h := by
  unfold Bc
  rw [dite_eq_left (idx_lt bh h)]
  have : (⟨idx bh h, idx_lt bh h⟩ : Fin (mc bh))
      = (iso bh).symm ⟨bh h, mem_image_of_mem bh (mem_univ h)⟩ := Fin.ext rfl
  rw [this, OrderIso.apply_symm_apply]

theorem Bc_strict (i j : ℕ) (hij : i < j) (hj : j < mc bh) : Bc bh i < Bc bh j := by
  have hi : i < mc bh := lt_trans hij hj
  unfold Bc
  rw [dite_eq_left hi, dite_eq_left hj]
  exact Subtype.coe_lt_coe.2 ((iso bh).strictMono (show (⟨i, hi⟩ : Fin (mc bh)) < ⟨j, hj⟩ from hij))

theorem Bc_mem {j : ℕ} (hj : j < mc bh) : ∃ h, bh h = Bc bh j := by
  obtain ⟨h, -, hh⟩ := mem_image.1 (iso bh ⟨j, hj⟩).2
  exact ⟨h, by unfold Bc; rw [dite_eq_left hj]; exact hh⟩

theorem idx_of {h : H} {j : ℕ} (hj : j < mc bh) (hh : bh h = Bc bh j) : idx bh h = j := by
  have h1 : (⟨bh h, mem_image_of_mem bh (mem_univ h)⟩ : Sv bh) = iso bh ⟨j, hj⟩ := by
    apply Subtype.ext
    show bh h = (iso bh ⟨j, hj⟩).1
    rw [hh]; unfold Bc; rw [dite_eq_left hj]
  unfold idx
  rw [h1, OrderIso.symm_apply_apply]

theorem nc_pos {j : ℕ} (hj : j < mc bh) : 0 < nc bh j := by
  obtain ⟨h, hh⟩ := Bc_mem bh hj
  exact card_pos.2 ⟨h, mem_filter.2 ⟨mem_univ h, idx_of bh hj hh⟩⟩

theorem fiber (w : H → ℝ) (F : ℝ → ℝ) :
    ∑ h, w h * F (bh h) = ∑ j ∈ range (mc bh), pc bh w j * F (Bc bh j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (mc bh)) (g := idx bh)
    (fun h _ => mem_range.2 (idx_lt bh h))]
  refine sum_congr rfl fun j _ => ?_
  unfold pc
  rw [Finset.sum_mul]
  refine sum_congr rfl fun h hh => ?_
  have hj := (mem_filter.1 hh).2
  rw [← hj, Bc_idx]

theorem fiber_card (F : ℝ → ℝ) :
    ∑ h, F (bh h) = ∑ j ∈ range (mc bh), (nc bh j : ℝ) * F (Bc bh j) := by
  have h1 := fiber bh (fun _ => (1 : ℝ)) F
  simp only [one_mul] at h1
  rw [h1]
  refine sum_congr rfl fun j _ => ?_
  simp only [pc, nc, Finset.sum_const, nsmul_eq_mul, mul_one]

variable {N : ℕ} (πh : H → ℝ) {p e : ℝ} {x : Fin (N + 1) → ℝ} {ρ : ℕ → ℝ}

theorem ext_eq (hx : ∀ i : Fin (N + 1), x i = ρ i) {k : ℕ} (hk : k ≤ N) : ext x k = ρ k := by
  rw [ext_lt x (Nat.lt_succ_of_le hk), hx]

theorem T_ext (hx : ∀ i : Fin (N + 1), x i = ρ i) (b : ℝ) (t : ℕ) :
    CohortNondegenerate.T N b (ext x) t = CohortBox.T N b ρ t := by
  rw [SmallIssuanceModel.T_eq]
  unfold CohortNondegenerate.T
  exact sum_congr rfl fun k hk => by rw [ext_eq hx (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)]

theorem Φ_zero (hx : ∀ i : Fin (N + 1), x i = ρ i) (i : Fin (N + 1)) (hi : (i : ℕ) = 0) :
    Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p (x, e) i = ρ 0 - 1 := by
  simp only [Φ, ite_eq_left hi]
  rw [hx i, hi]

theorem Φ_eq (hx : ∀ i : Fin (N + 1), x i = ρ i) (i : Fin (N + 1)) (hi : (i : ℕ) ≠ 0) :
    Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p (x, e) i
      = ρ i ^ p - CohortBox.RHS N πh bh p e ρ i := by
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  simp only [Φ, ite_eq_right hi, T_ext hx]
  rw [ext_eq hx hiN]
  unfold CohortBox.RHS
  have A : ∑ j ∈ range (mc bh), pc bh πh j *
        (CohortBox.T N (Bc bh j) ρ i / CohortBox.T N (Bc bh j) ρ 0)
      = ∑ h, πh h * (CohortBox.T N (bh h) ρ i / CohortBox.T N (bh h) ρ 0) :=
    (fiber bh πh fun v => CohortBox.T N v ρ i / CohortBox.T N v ρ 0).symm
  have C : ∑ l ∈ Ico 1 (i : ℕ), ext x l ^ p * ∑ j ∈ range (mc bh),
        (nc bh j : ℝ) * (CohortBox.T N (Bc bh j) ρ i / CohortBox.T N (Bc bh j) ρ l)
      = ∑ l ∈ Ico 1 (i : ℕ), ρ l ^ p * ∑ h, CohortBox.T N (bh h) ρ i / CohortBox.T N (bh h) ρ l :=
    sum_congr rfl fun l hl => by
      rw [ext_eq hx (by have := (mem_Ico.1 hl).2; omega),
        fiber_card bh fun v => CohortBox.T N v ρ i / CohortBox.T N v ρ l]
  rw [A, C]

theorem isFix_of_zero (hx : ∀ i : Fin (N + 1), x i = ρ i) (hpos : ∀ i, 0 < x i)
    (hz : Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p (x, e) = 0) :
    CohortBox.IsFix N πh bh p e ρ := by
  refine ⟨?_, fun k hk => ?_, fun t ht1 htN => ?_⟩
  · have h0 := congrFun hz ⟨0, Nat.succ_pos N⟩
    rw [Φ_zero bh πh hx _ rfl, Pi.zero_apply] at h0
    linarith
  · have := hpos ⟨k, Nat.lt_succ_of_le hk⟩
    rwa [hx] at this
  · have h := congrFun hz ⟨t, Nat.lt_succ_of_le htN⟩
    rw [Φ_eq bh πh hx _ (by show t ≠ 0; omega), Pi.zero_apply] at h
    exact sub_eq_zero.1 h

theorem zero_of_isFix (hx : ∀ i : Fin (N + 1), x i = ρ i) (hf : CohortBox.IsFix N πh bh p e ρ) :
    Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p (x, e) = 0 := by
  obtain ⟨h0, -, hfix⟩ := hf
  funext i
  rw [Pi.zero_apply]
  by_cases hi : (i : ℕ) = 0
  · rw [Φ_zero bh πh hx i hi, h0, sub_self]
  · rw [Φ_eq bh πh hx i hi, hfix i (Nat.one_le_iff_ne_zero.2 hi) (Nat.lt_succ_iff.1 i.2), sub_self]

end Classes

/-- The vector of a path on `0..N`. -/
def vec {N : ℕ} (ρ : ℕ → ℝ) : Fin (N + 1) → ℝ := fun i => ρ i

/-! ## (3) Uniqueness for small issuance, any households -/

theorem unique_small_household {H : Type*} [Fintype H] (bh : H → ℝ) {N : ℕ} {πh : H → ℝ} {p : ℝ}
    (hp : 1 < p) (hN : 1 ≤ N) (hb : ∀ h, 0 < bh h) (hπ : ∀ h, 0 ≤ πh h) (hπp : 0 < ∑ h, πh h) :
    ∃ ē > 0, ∀ e, 0 ≤ e → e < ē → ∀ ρ ρ' : ℕ → ℝ, CohortBox.IsFix N πh bh p e ρ →
      CohortBox.IsFix N πh bh p e ρ' → ∀ k ≤ N, ρ k = ρ' k := by
  have hB : ∀ j < mc bh, 0 < Bc bh j := fun j hj => by
    obtain ⟨h, hh⟩ := Bc_mem bh hj
    rw [← hh]; exact hb h
  have hBm : ∀ i j, i < j → j < mc bh → Bc bh i < Bc bh j := Bc_strict bh
  have hπc : ∀ j < mc bh, 0 ≤ pc bh πh j := fun j _ => sum_nonneg fun h _ => hπ h
  have hπcp : 0 < ∑ j ∈ range (mc bh), pc bh πh j := by
    have h1 := fiber bh πh fun _ => 1
    simp only [mul_one] at h1
    rw [← h1]; exact hπp
  have hn : ∀ j < mc bh, 0 < nc bh j := fun j hj => nc_pos bh hj
  have hvec : ∀ ρ : ℕ → ℝ, ∀ i : Fin (N + 1), vec ρ i = ρ i := fun _ _ => rfl
  have hvpos : ∀ (e : ℝ) (ρ : ℕ → ℝ), CohortBox.IsFix N πh bh p e ρ → ∀ i : Fin (N + 1),
      0 < vec ρ i := fun e ρ hf i => hf.2.1 i (Nat.lt_succ_iff.1 i.2)
  obtain ⟨m₀, hm₀, M₀, hbox⟩ :=
    SmallIssuanceModel.box_unif (N := N) (n := nc bh) hp hN hB hπc hπcp hn
  by_cases hz0 : ∃ x : Fin (N + 1) → ℝ, (∀ i, 0 < x i) ∧
      Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p (x, 0) = 0
  · obtain ⟨x0, hx0, hz⟩ := hz0
    obtain ⟨ē, hē, hu⟩ := SmallIssuanceModel.unique_small_issuance_model (n := nc bh)
      hp hN hB hBm hπc hπcp hn hx0 hz
    refine ⟨ē, hē, fun e he0 he ρ ρ' hf hf' k hk => ?_⟩
    have hxy := hu e he0 he (vec ρ) (vec ρ') (hvpos e ρ hf) (hvpos e ρ' hf')
      (zero_of_isFix bh πh (hvec ρ) hf) (zero_of_isFix bh πh (hvec ρ') hf')
    exact congrFun hxy ⟨k, Nat.lt_succ_of_le hk⟩
  · set K : Set (Fin (N + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc m₀ M₀ with hKdef
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hKpos : ∀ x ∈ K, ∀ i, 0 < x i := fun x hx i =>
      lt_of_lt_of_le hm₀ (hx i (Set.mem_univ _)).1
    have hcont : ContinuousOn (Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p)
        (K ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun q hq => (cd_Φ hB (hKpos q.1 hq.1) q.2).continuousAt.continuousWithinAt
    have h0 : ∀ x ∈ K, Φ N (mc bh) (Bc bh) (pc bh πh) (fun j => (nc bh j : ℝ)) p (x, 0) ≠ 0 :=
      fun x hxK hz => hz0 ⟨x, hKpos x hxK, hz⟩
    obtain ⟨ε, hε, hne⟩ := no_zero_near hK hcont h0
    refine ⟨min ε 1, lt_min hε one_pos, fun e he0 he ρ ρ' hf _ k _ => ?_⟩
    exfalso
    have he1 : e ≤ 1 := (lt_of_lt_of_le he (min_le_right _ _)).le
    have hz := zero_of_isFix bh πh (hvec ρ) hf
    have hxK : vec ρ ∈ K := fun i _ => hbox (vec ρ) e he0 he1 (hvpos e ρ hf) hz i
    exact hne e he0 (lt_of_lt_of_le he (min_le_left _ _)) _ hxK hz

/-! ## (4) The stage-364 economy -/

open PathUniquenessNoIssuance

open IssuanceReduction in
/-- **Uniqueness for small issuance in the economy.** For given growth `g`, payout share `σ`, risk
aversion `γ > 1`, patience `b` and initial holdings `x0`, there is `c̄ > 0` such that for every issuance
coefficient `c ∈ [0, c̄)` all equilibria with positive prices have the same return path on `0..N`. -/
theorem unique_small_issuance_economy {H : Type*} [Fintype H] (g σ γ : ℝ) (b x0 : H → ℝ)
    (hb : ∀ h, 0 < b h) (hg : 0 ≤ g) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ : 1 < γ)
    (hx0 : ∀ h, 0 ≤ x0 h) (hx0p : 0 < ∑ h, x0 h) (N : ℕ) (hN : 1 ≤ N) :
    ∃ cmax > 0, ∀ c, 0 ≤ c → c < cmax → ∀ (x x' : ℕ → H → ℝ) (Q Q' : ℕ → ℝ),
      IsEqN g σ c γ b x0 N x Q → (∀ t < N, 0 < Q t) →
      IsEqN g σ c γ b x0 N x' Q' → (∀ t < N, 0 < Q' t) →
      ∀ t ≤ N, rho (rr γ Q) t = rho (rr γ Q') t := by
  have hg1 : 0 < 1 + g := by linarith
  have ham : 0 < amp g σ := by
    unfold amp
    have : 0 ≤ g * (1 - σ) := mul_nonneg hg (by linarith)
    linarith
  have ha : 0 < amp g σ / (1 + g) := div_pos ham hg1
  have hγ0 : 0 < γ := by linarith
  have hκ0 : 0 < (γ - 1) / γ := div_pos (by linarith) hγ0
  have hκ1 : (γ - 1) / γ < 1 := by rw [div_lt_one hγ0]; linarith
  have hp : 1 < ((γ - 1) / γ)⁻¹ := by rw [inv_eq_one_div, one_lt_div hκ0]; exact hκ1
  obtain ⟨ē, hē, hu⟩ := unique_small_household
    (fun h => b h * (amp g σ / (1 + g)) ^ ((γ - 1) / γ)) (N := N)
    (πh := fun h => x0 h / (amp g σ / (1 + g))) hp hN
    (fun h => mul_pos (hb h) (Real.rpow_pos_of_pos ha _))
    (fun h => div_nonneg (hx0 h) ha.le)
    (by rw [← Finset.sum_div]; exact div_pos hx0p ha)
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = g * σ / (1 + g) / (amp g σ / (1 + g)) := ⟨_, rfl⟩
  have hk : 0 ≤ k := by
    rw [hkdef]; exact div_nonneg (div_nonneg (mul_nonneg hg hσ) hg1.le) ha.le
  refine ⟨ē / (k + 1), div_pos hē (by linarith), fun c hc0 hc x x' Q Q' he hQ he' hQ' t ht => ?_⟩
  have hec : g * σ * c / (1 + g) / (amp g σ / (1 + g)) = k * c := by rw [hkdef]; ring
  have he0 : 0 ≤ g * σ * c / (1 + g) / (amp g σ / (1 + g)) := by
    rw [hec]; exact mul_nonneg hk hc0
  have heē : g * σ * c / (1 + g) / (amp g σ / (1 + g)) < ē := by
    rw [hec]
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < k + 1)).1 hc
    nlinarith
  have h := hu _ he0 heē _ _
    (CohortNormalForm.to_normal g σ c γ b x0 hb hg1 ham hγ N x Q he hQ)
    (CohortNormalForm.to_normal g σ c γ b x0 hb hg1 ham hγ N x' Q' he' hQ') t ht
  have hα : ((amp g σ / (1 + g)) ^ ((γ - 1) / γ)) ^ t ≠ 0 :=
    pow_ne_zero _ (Real.rpow_pos_of_pos ha _).ne'
  exact (div_left_inj' hα).1 h

end SmallIssuanceEconomy

end

#print axioms SmallIssuanceEconomy.unique_small_household
#print axioms SmallIssuanceEconomy.unique_small_issuance_economy

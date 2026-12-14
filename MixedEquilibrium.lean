import UtilTree

/-! Stage 577: equilibrium when households differ in risk aversion, every `γ_i ≥ 1`
(log and CRRA households trading in the same event tree).

Each household `i` has CRRA coefficient `g i ≥ 1`. A household with `g i = 1` gets stage 574's
`logCap E` (log up to `E`). A household with `g i > 1` gets stage 574's `crra (g i)`, which is
exactly its CRRA utility. Stage 575 gives an equilibrium for these utilities.

`lift` is stage 576's argument stated once for any concave objective `w` that agrees with the
household's `Util` on `(0, E]`. If the equilibrium plan stays below `E` and is optimal for the
`Util`, it is also optimal for `w`. Suppose a rival plan were strictly `w`-better. A small step
toward it keeps consumption below `E`, where the two objectives agree. Concavity of `w` makes
that step strictly better, which contradicts optimality for the `Util`.

Status: PROVED (Lean-clean 2026-11-29, axioms propext/Classical.choice/Quot.sound). -/

noncomputable section

open Finset Filter Topology
open UtilFloor UtilTree

namespace MixedEquilibrium

variable {Nd J I : Type*} [Fintype Nd] [Fintype J] [Fintype I] [DecidableEq Nd] [DecidableEq J]

/-- Expected utility for a period utility `w`. -/
def W (w : ℝ → ℝ) (π c : Nd → ℝ) : ℝ := ∑ n, π n * w (c n)

/-- Concavity of `w` on the positive reals, in the form the lift uses. -/
def Conc (w : ℝ → ℝ) : Prop := ∀ x y t : ℝ, 0 < x → 0 < y → 0 ≤ t → t ≤ 1 →
  (1 - t) * w x + t * w y ≤ w ((1 - t) * x + t * y)

omit [DecidableEq Nd] in
theorem W_comb {w : ℝ → ℝ} (hw : Conc w) (π c c' : Nd → ℝ) (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, 0 < c n) (hc' : ∀ n, 0 < c' n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * W w π c + t * W w π c' ≤ W w π (fun n => (1 - t) * c n + t * c' n) := by
  unfold W
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (hw _ _ t (hc n) (hc' n) ht0 ht1) (hπ n).le
  linarith

omit [DecidableEq Nd] in
theorem U_eq_W (V : Util) (w : ℝ → ℝ) {E : ℝ} (hVw : ∀ c, 0 < c → c ≤ E → V.u c = w c)
    (π c : Nd → ℝ) (hc : ∀ n, 0 < c n) (h : ∀ n, c n ≤ E) : U V π c = W w π c := by
  unfold U W
  exact Finset.sum_congr rfl fun n _ => by rw [hVw _ (hc n) (h n)]

omit [DecidableEq J] in
omit [DecidableEq Nd] in
/-- **The lift.** Optimality for a `Util` transfers to any concave `w` that agrees with it on
`(0, E]`, provided the optimal plan stays strictly below `E`. -/
theorem lift (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (tr : Nd → J → Bool)
    (V : Util) (w : ℝ → ℝ) (hw : Conc w) {E : ℝ} (hVw : ∀ c, 0 < c → c ≤ E → V.u c = w c)
    (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n) (θ : Nd → J → ℝ)
    (hmask : ∀ n j, tr n j = false → θ n j = 0) (hpos : ∀ n, 0 < cons par d q e θ n)
    (hlt : ∀ n, cons par d q e θ n < E)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) → U V π (cons par d q e θ') ≤ U V π (cons par d q e θ))
    (θ' : Nd → J → ℝ) (hm' : ∀ n j, tr n j = false → θ' n j = 0)
    (hp' : ∀ n, 0 < cons par d q e θ' n) :
    W w π (cons par d q e θ') ≤ W w π (cons par d q e θ) := by
  by_contra hcon
  push Not at hcon
  set c := cons par d q e θ with hcdef
  set c' := cons par d q e θ' with hc'def
  let θt : ℝ → Nd → J → ℝ := fun t n j => (1 - t) * θ n j + t * θ' n j
  have hct : ∀ t n, cons par d q e (θt t) n = (1 - t) * c n + t * c' n := fun t n => by
    simp only [θt, hcdef, hc'def]
    rw [cons_comb]; ring
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, (1 - t) * c n + t * c' n < E := by
    rw [Filter.eventually_all]
    intro n
    have hcont : Tendsto (fun t : ℝ => (1 - t) * c n + t * c' n) (𝓝[>] 0) (𝓝 (c n)) := by
      have : Continuous fun t : ℝ => (1 - t) * c n + t * c' n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hcont.eventually (gt_mem_nhds (hlt n))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have hposT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htE, ht1, ht0⟩ := (hnear.and (hsmall.and hposT)).exists
  have hpt : ∀ n, 0 < (1 - t) * c n + t * c' n := fun n => by
    nlinarith [mul_pos (sub_pos.2 ht1) (hpos n), mul_pos ht0 (hp' n)]
  have hmt : ∀ n j, tr n j = false → θt t n j = 0 := fun n j h => by
    simp only [θt, hmask n j h, hm' n j h, mul_zero, add_zero]
  have hle := hopt (θt t) hmt fun n => by rw [hct]; exact hpt n
  have hfun : cons par d q e (θt t) = fun n => (1 - t) * c n + t * c' n := funext (hct t)
  rw [hfun, U_eq_W V w hVw π _ hpt fun n => (htE n).le,
    U_eq_W V w hVw π c hpos fun n => (hlt n).le] at hle
  have hcomb := W_comb hw π c c' hπ hpos hp' ht0.le ht1.le
  have : (1 - t) * W w π c + t * W w π c' > W w π c := by
    nlinarith [mul_lt_mul_of_pos_left hcon ht0]
  linarith

/-- CRRA period utility for `γ ≥ 1`: `log` at `γ = 1`, stage 390's `cu γ` above. -/
def mu (γ c : ℝ) : ℝ := if γ = 1 then Real.log c else cu γ c

theorem mu_conc {γ : ℝ} (hγ : 1 ≤ γ) : Conc (mu γ) := by
  intro x y t hx hy ht0 ht1
  unfold mu
  split_ifs with h
  · have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy)
      (sub_nonneg.2 ht1) ht0 (by ring)
    simpa only [smul_eq_mul] using this
  · exact comb (crra γ (lt_of_le_of_ne hγ (Ne.symm h))) hx hy ht0 ht1

/-- Household `i`'s `Util`: capped log if `g i = 1`, CRRA otherwise. -/
def Vm (g : I → ℝ) (hg : ∀ i, 1 ≤ g i) (E : ℝ) (hE : 0 < E) (i : I) : Util :=
  if h : g i = 1 then logCap E hE else crra (g i) (lt_of_le_of_ne (hg i) (Ne.symm h))

omit [Fintype I] in
theorem Vm_u (g : I → ℝ) (hg : ∀ i, 1 ≤ g i) {E : ℝ} (hE : 0 < E) (i : I) :
    ∀ c, 0 < c → c ≤ E → (Vm g hg E hE i).u c = mu (g i) c := by
  intro c _ hc
  unfold Vm mu
  split_ifs with h
  · exact logCap_u_eq hE hc
  · rfl

/-- **Equilibrium with heterogeneous risk aversion, every `γ_i ≥ 1`.** Positive traded prices,
masked portfolios with positive consumption, each household's plan optimal for its own CRRA
utility (log when `γ_i = 1`) among all masked plans with positive consumption, every asset
market clearing, and aggregate consumption equal to aggregate endowment. -/
theorem mixed_equilibrium_exists [Nonempty I] (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (g : I → ℝ) (hg : ∀ i, 1 ≤ g i)
    (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n) (he : ∀ i n, 0 < e i n) :
    ∃ q : Nd → J → ℝ, (∀ n j, tr n j = true → 0 < q n j) ∧ ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        W (mu (g i)) (π i) (cons par d q (e i) θ') ≤
          W (mu (g i)) (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 1 + ∑ n, ∑ l, e l n := ⟨_, rfl⟩
  have hS : 0 ≤ ∑ n, ∑ l, e l n :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => (he l n).le
  have hE : 0 < E := by linarith
  obtain ⟨q, hq, θ, hmask, hpos, hopt, hclr⟩ := UtilTree.equilibrium_exists (I := I) par rank
    hrank R hR d hd tr M hM hinvM (Vm g hg E hE) π e hπ he
  have hlt : ∀ i n, cons par d q (e i) (θ i) n < E := by
    intro i n
    have h1 : cons par d q (e i) (θ i) n ≤ ∑ i', cons par d q (e i') (θ i') n :=
      Finset.single_le_sum (f := fun i' => cons par d q (e i') (θ i') n)
        (fun i' _ => (hpos i' n).le) (Finset.mem_univ i)
    have h2 : ∑ l, e l n ≤ ∑ n', ∑ l, e l n' :=
      Finset.single_le_sum (f := fun n' => ∑ l, e l n')
        (fun n' _ => Finset.sum_nonneg fun l _ => (he l n').le) (Finset.mem_univ n)
    rw [(hclr n).2] at h1
    linarith
  refine ⟨q, hq, θ, hmask, hpos, fun i θ' hm' hp' => ?_, hclr⟩
  exact lift par d q tr (Vm g hg E hE i) (mu (g i)) (mu_conc (hg i)) (Vm_u g hg hE i)
    (π i) (e i) (hπ i) (θ i) (hmask i) (hpos i) (hlt i) (hopt i) θ' hm' hp'

end MixedEquilibrium

end

#print axioms MixedEquilibrium.mixed_equilibrium_exists

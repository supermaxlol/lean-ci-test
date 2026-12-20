/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SaverOptimalityAll

/-!
# Voted ownership: shares as a distribution, saving from patience, and a vote on the rule (Stage 882)

Stage 881 left three gaps. Its share vector was any real vector, with the number of households `n`
a free parameter. Its saving rates were inputs. Its issuance rule was imposed, not chosen. This
stage closes each gap in the same issuance model.

**Part A. Shares are a distribution.** `n` is now `Fintype.card I`, the number of households.
`issue_simplex`: if shares are non-negative and sum to one, they still are after issuance with
`λ ∈ [0, 1]`. `issue_dev`: the deviation from equal shares is multiplied by
`ρ(λ) = (1 + λ γ) / (1 + γ)`.

**Part B. Saving comes from patience.** A household with log utility, patience `β` and gross return
`R` consumes `1 - β` of its wealth. `rule_is_optimal` restates Stages 264 and 277: this rule reaches
the value function, and every feasible plan with convergent utility does no better. So the saving
rate equals patience (`saving_is_patience`), as a result, not an assumption.
* `share_step`: when every household follows its optimal rule and wealth compounds at a common
  return, shares move by `s'_h = β_h s_h / Σ_k β_k s_k`.
* `impatient_share_vanishes`: if household `h` is more patient than household `k`, the share of `k`
  tends to zero. Pro rata compounding hands ownership to the most patient.
* `equal_part_floor`, `equal_part_positive`: any issuance with an equal part (`λ < 1`, `γ > 0`) puts
  every share above `(1 - λ) γ / (n (1 + γ))`, whatever savings did before it.

**Part C. A vote on the rule.** Each household votes for the rule that gives it the larger share
next date. Voters have weights `w`.
* `support_lower`, `support_higher`: between two rules `λ < λ'`, the weight voting for the lower
  one is the weight of households below the equal share `1/n`; the weight for the higher one is
  the weight above it. Preferences do not depend on which two rules are compared.
* `low_beats_iff`, `high_beats_iff`: so the most mixed rule beats every other rule in a pairwise
  vote exactly when weight below the mean exceeds weight above it, and pure pro rata wins exactly
  when the reverse holds.
* `below_invariant`, `above_invariant`: issuance never moves a household across the mean.
* `vote_constant_fixed_weights`, `vote_constant_share_weighted`: hence the voted rule is the same at
  every date, both under one vote per household and under votes weighted by shares.
  `voted_closed_form`: the voted path is the fixed-rule path `s_t - 1/n = ρ^t (s_0 - 1/n)`.
* `per_head_mixes`, `share_weighted_freezes`, `share_weighted_frozen`: with shares
  `(3/5, 1/5, 1/5)`, one vote per household picks the mixed rule, while votes weighted by shares
  pick pro rata and the distribution never changes.

So a self-interested vote never produces the reciprocal switch of Stage 881. It always picks a fixed
rule, and by `ReciprocalOwnership.no_fixed_rule` a fixed rule misses one of the two goals when some
share starts outside the band. The switch needs something the vote does not see.

**Not claimed.** Voters are myopic: they compare next-date shares only. Patience and the common
return are given; there are no prices or production in the issuance step. The vote is pairwise
majority among rules; no agenda, coalition or strategic voting is modelled.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace VotedOwnership

variable {I : Type*} [Fintype I]

/-! ### Part A: shares as a distribution -/

/-- Non-negative shares that sum to one. -/
def Simplex (s : I → ℝ) : Prop := (∀ i, 0 ≤ s i) ∧ ∑ i, s i = 1

/-- Issuance step with `n = card I`: the fraction `λ` of new shares goes pro rata, the rest equally. -/
def issue (γ lam : ℝ) (s : I → ℝ) : I → ℝ :=
  fun i => ((1 + lam * γ) * s i + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ)

/-- Factor on the deviation from equal shares. -/
def rho (γ lam : ℝ) : ℝ := (1 + lam * γ) / (1 + γ)

theorem card_pos_real [Nonempty I] : (0 : ℝ) < (Fintype.card I : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem issue_simplex [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hs : Simplex s) : Simplex (issue γ lam s) := by
  have hn := card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · unfold issue
    apply div_nonneg _ h1γ.le
    have h1 : 0 ≤ (1 + lam * γ) * s i := mul_nonneg (by nlinarith) (hs.1 i)
    have h2 : 0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) :=
      div_nonneg (mul_nonneg (by linarith) hγ) hn.le
    linarith
  · unfold issue
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hs.2]
    have e : (Fintype.card I : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ)) = (1 - lam) * γ := by
      field_simp
    rw [e, div_eq_one_iff_eq h1γ.ne']
    ring

theorem issue_dev [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ) :
    issue γ lam s i - 1 / (Fintype.card I : ℝ) = rho γ lam * (s i - 1 / (Fintype.card I : ℝ)) := by
  have hn := card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold issue rho
  field_simp
  ring

theorem issue_one (γ : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) : issue γ 1 s = s := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  funext i
  unfold issue
  rw [sub_self, zero_mul, zero_div, add_zero, one_mul]
  field_simp

/-! ### Part B: saving rates from patience -/

/-- Wealth along the patience rule: consume `1 - β` of wealth, carry `β` at gross return `R`. -/
def rulePath (β R W0 : ℝ) (t : ℕ) : ℝ := (β * R) ^ t * W0

theorem rule_feasible (β R W0 : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hR : 0 < R) (hW0 : 0 < W0)
    (t : ℕ) :
    0 < (1 - β) * rulePath β R W0 t ∧ (1 - β) * rulePath β R W0 t < rulePath β R W0 t ∧
      rulePath β R W0 (t + 1) = R * (rulePath β R W0 t - (1 - β) * rulePath β R W0 t) := by
  have hp : 0 < rulePath β R W0 t := mul_pos (pow_pos (mul_pos hβ hR) t) hW0
  refine ⟨mul_pos (by linarith) hp, by nlinarith, ?_⟩
  unfold rulePath
  rw [pow_succ]
  ring

/-- What the household carries forward is the fraction `β` of wealth. -/
theorem saving_is_patience (β W : ℝ) : W - (1 - β) * W = β * W := by ring

/-- **The patience rule is optimal** (Stages 264 and 277). -/
theorem rule_is_optimal (β R W0 : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hR : 0 < R) (hW0 : 0 < W0) :
    Tendsto (fun T : ℕ => ∑ t ∈ Finset.range T, β ^ t * Real.log ((1 - β) * rulePath β R W0 t))
        atTop (𝓝 (BellmanContraction.saverValue β R W0)) ∧
      ∀ (c W : ℕ → ℝ), W 0 = W0 → (∀ t, 0 < c t) → (∀ t, c t < W t) →
        (∀ t, W (t + 1) = R * (W t - c t)) → ∀ U : ℝ,
        Tendsto (fun T : ℕ => ∑ t ∈ Finset.range T, β ^ t * Real.log (c t)) atTop (𝓝 U) →
          U ≤ BellmanContraction.saverValue β R W0 := by
  refine ⟨SaverOptimality.rule_value β R W0 hβ hβ1 hR hW0, fun c W h0 hc hcW hW U hU => ?_⟩
  have h := SaverOptimalityAll.rule_optimal_all β R hβ hβ1 hR c W hc hcW hW U hU
  rwa [h0] at h

/-- A household's share of total wealth. -/
def shareOf (W : I → ℝ) (h : I) : ℝ := W h / ∑ k, W k

/-- Shares when every household saves its optimal fraction `β_h` at a common return. -/
theorem share_step [Nonempty I] (β : I → ℝ) (R : ℝ) (W : I → ℝ) (hR : 0 < R)
    (hβ : ∀ h, 0 < β h) (hW : ∀ h, 0 < W h) (h : I) :
    shareOf (fun k => R * (β k * W k)) h = β h * shareOf W h / ∑ k, β k * shareOf W k := by
  have hS : 0 < ∑ k, W k := Finset.sum_pos (fun k _ => hW k) Finset.univ_nonempty
  have hB : 0 < ∑ k, β k * W k :=
    Finset.sum_pos (fun k _ => mul_pos (hβ k) (hW k)) Finset.univ_nonempty
  unfold shareOf
  rw [← Finset.mul_sum]
  have e : ∑ k, β k * (W k / ∑ j, W j) = (∑ k, β k * W k) / ∑ j, W j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e]
  field_simp

/-- **Pro rata compounding hands ownership to the most patient.** -/
theorem impatient_share_vanishes (β : I → ℝ) (R : ℝ) (W0 : I → ℝ) (hR : 0 < R)
    (hβ : ∀ h, 0 < β h) (hW0 : ∀ h, 0 < W0 h) (h k : I) (hhk : β k < β h) :
    Tendsto (fun t : ℕ => shareOf (fun j => rulePath (β j) R (W0 j) t) k) atTop (𝓝 0) := by
  have hq0 : 0 ≤ β k / β h := (div_pos (hβ k) (hβ h)).le
  have hq1 : β k / β h < 1 := (div_lt_one (hβ h)).2 hhk
  have hlim : Tendsto (fun t : ℕ => (β k / β h) ^ t * (W0 k / W0 h)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (W0 k / W0 h)
  have hp : ∀ t j, 0 < rulePath (β j) R (W0 j) t :=
    fun t j => mul_pos (pow_pos (mul_pos (hβ j) hR) t) (hW0 j)
  refine squeeze_zero (fun t => ?_) (fun t => ?_) hlim
  · exact div_nonneg (hp t k).le (Finset.sum_nonneg fun j _ => (hp t j).le)
  · have hle : rulePath (β h) R (W0 h) t ≤ ∑ j, rulePath (β j) R (W0 j) t :=
      Finset.single_le_sum (f := fun j => rulePath (β j) R (W0 j) t)
        (fun j _ => (hp t j).le) (Finset.mem_univ h)
    have e : rulePath (β k) R (W0 k) t / rulePath (β h) R (W0 h) t
        = (β k / β h) ^ t * (W0 k / W0 h) := by
      have hh := hβ h
      have hw := hW0 h
      unfold rulePath
      rw [mul_pow, mul_pow, div_pow]
      field_simp
    unfold shareOf
    rw [← e]
    exact div_le_div_of_nonneg_left (hp t k).le (hp t h) hle

/-- **An equal part puts a floor under every share.** -/
theorem equal_part_floor [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hs : ∀ i, 0 ≤ s i) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ issue γ lam s i := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold issue
  rw [div_le_div_iff_of_pos_right h1γ]
  have := mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 + lam * γ) (hs i)
  linarith

theorem equal_part_positive [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hs : ∀ i, 0 ≤ s i) (i : I) : 0 < issue γ lam s i := by
  have hn := card_pos_real (I := I)
  have hf : 0 < (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) :=
    div_pos (div_pos (mul_pos (by linarith) hγ) hn) (by linarith)
  exact lt_of_lt_of_le hf (equal_part_floor γ lam s hγ.le hl0 hs i)

/-! ### Part C: a vote on the issuance rule -/

/-- Weight of voters who get a strictly larger next share under `l` than under `l'`. -/
def support (γ : ℝ) (w s : I → ℝ) (l l' : ℝ) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h => issue γ l' s h < issue γ l s h), w h

/-- Weight of households below the equal share. -/
def below (w s : I → ℝ) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h => s h < 1 / (Fintype.card I : ℝ)), w h

/-- Weight of households above the equal share. -/
def above (w s : I → ℝ) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h => 1 / (Fintype.card I : ℝ) < s h), w h

theorem issue_gap [Nonempty I] (γ l l' : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ) :
    issue γ l s i - issue γ l' s i
      = (γ * (l' - l) / (1 + γ)) * (1 / (Fintype.card I : ℝ) - s i) := by
  have hn := card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold issue
  field_simp
  ring

theorem issue_gap' [Nonempty I] (γ l l' : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ) :
    issue γ l' s i - issue γ l s i
      = (γ * (l' - l) / (1 + γ)) * (s i - 1 / (Fintype.card I : ℝ)) := by
  have hn := card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold issue
  field_simp
  ring

theorem support_lower [Nonempty I] (γ l l' : ℝ) (w s : I → ℝ) (hγ : 0 < γ) (hll : l < l') :
    support γ w s l l' = below w s := by
  have hk : 0 < γ * (l' - l) / (1 + γ) := div_pos (mul_pos hγ (by linarith)) (by linarith)
  unfold support below
  rw [Finset.filter_congr (fun h _ => by
    rw [← sub_pos, issue_gap γ l l' s h hγ.le, mul_pos_iff_of_pos_left hk, sub_pos])]

theorem support_higher [Nonempty I] (γ l l' : ℝ) (w s : I → ℝ) (hγ : 0 < γ) (hll : l < l') :
    support γ w s l' l = above w s := by
  have hk : 0 < γ * (l' - l) / (1 + γ) := div_pos (mul_pos hγ (by linarith)) (by linarith)
  unfold support above
  rw [Finset.filter_congr (fun h _ => by
    rw [← sub_pos, issue_gap' γ l l' s h hγ.le, mul_pos_iff_of_pos_left hk, sub_pos])]

/-- **The lower rule wins the pairwise vote iff weight below the mean exceeds weight above.** -/
theorem low_beats_iff [Nonempty I] (γ l l' : ℝ) (w s : I → ℝ) (hγ : 0 < γ) (hll : l < l') :
    support γ w s l' l < support γ w s l l' ↔ above w s < below w s := by
  rw [support_lower γ l l' w s hγ hll, support_higher γ l l' w s hγ hll]

/-- **The higher rule wins the pairwise vote iff weight above the mean exceeds weight below.** -/
theorem high_beats_iff [Nonempty I] (γ l l' : ℝ) (w s : I → ℝ) (hγ : 0 < γ) (hll : l < l') :
    support γ w s l l' < support γ w s l' l ↔ below w s < above w s := by
  rw [support_lower γ l l' w s hγ hll, support_higher γ l l' w s hγ hll]

theorem rho_pos (γ lam : ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) : 0 < rho γ lam :=
  div_pos (by nlinarith) (by linarith)

theorem rho_le_one (γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) : rho γ lam ≤ 1 :=
  (div_le_one (by linarith)).2 (by nlinarith)

theorem below_invariant [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) :
    issue γ lam s i < 1 / (Fintype.card I : ℝ) ↔ s i < 1 / (Fintype.card I : ℝ) := by
  have e := issue_dev γ lam s i hγ
  have hρ := rho_pos γ lam hγ hl0
  constructor
  · intro H
    by_contra H'
    push Not at H'
    have := mul_nonneg hρ.le (sub_nonneg.2 H')
    linarith
  · intro H
    have := mul_neg_of_pos_of_neg hρ (sub_neg.2 H)
    linarith

theorem above_invariant [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) :
    1 / (Fintype.card I : ℝ) < issue γ lam s i ↔ 1 / (Fintype.card I : ℝ) < s i := by
  have e := issue_dev γ lam s i hγ
  have hρ := rho_pos γ lam hγ hl0
  constructor
  · intro H
    by_contra H'
    push Not at H'
    have := mul_nonneg hρ.le (sub_nonneg.2 H')
    nlinarith
  · intro H
    have := mul_pos hρ (sub_pos.2 H)
    linarith

theorem below_issue [Nonempty I] (γ lam : ℝ) (w s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) :
    below w (issue γ lam s) = below w s := by
  unfold below
  rw [Finset.filter_congr (fun i _ => below_invariant γ lam s i hγ hl0)]

theorem above_issue [Nonempty I] (γ lam : ℝ) (w s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) :
    above w (issue γ lam s) = above w s := by
  unfold above
  rw [Finset.filter_congr (fun i _ => above_invariant γ lam s i hγ hl0)]

/-- The voted rule: the most mixed rule `lo` if weight below the mean wins, pro rata otherwise. -/
def votedRule (lo : ℝ) (w s : I → ℝ) : ℝ := if above w s < below w s then lo else 1

theorem votedRule_nonneg (lo : ℝ) (w s : I → ℝ) (hlo0 : 0 ≤ lo) : 0 ≤ votedRule lo w s := by
  unfold votedRule
  split_ifs <;> linarith

/-- Shares under the voted rule, with voting weights `wt s` that may depend on the shares. -/
def votedPath (γ lo : ℝ) (wt : (I → ℝ) → I → ℝ) (s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => issue γ (votedRule lo (wt (votedPath γ lo wt s0 t)) (votedPath γ lo wt s0 t))
      (votedPath γ lo wt s0 t)

theorem votedRule_issue [Nonempty I] (γ lam lo : ℝ) (w s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) :
    votedRule lo w (issue γ lam s) = votedRule lo w s := by
  unfold votedRule
  rw [below_issue γ lam w s hγ hl0, above_issue γ lam w s hγ hl0]

/-- **One vote per household (or any fixed weights): the voted rule never changes.** -/
theorem vote_constant_fixed_weights [Nonempty I] (γ lo : ℝ) (w s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hlo0 : 0 ≤ lo) (t : ℕ) :
    votedRule lo w (votedPath γ lo (fun _ => w) s0 t) = votedRule lo w s0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    exact votedRule_issue γ _ lo w _ hγ (votedRule_nonneg lo w _ hlo0)

theorem below_le_issue [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ)
    (hl1 : lam ≤ 1) (hi : s i < 1 / (Fintype.card I : ℝ)) : s i ≤ issue γ lam s i := by
  have e := issue_dev γ lam s i hγ
  have hρ1 := rho_le_one γ lam hγ hl1
  nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hi.le)]

theorem issue_le_above [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (i : I) (hγ : 0 ≤ γ)
    (hl1 : lam ≤ 1) (hi : 1 / (Fintype.card I : ℝ) < s i) : issue γ lam s i ≤ s i := by
  have e := issue_dev γ lam s i hγ
  have hρ1 := rho_le_one γ lam hγ hl1
  nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hi.le)]

theorem share_weighted_step [Nonempty I] (γ lo : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (hlo1 : lo ≤ 1) :
    votedRule lo (issue γ (votedRule lo s s) s) (issue γ (votedRule lo s s) s)
      = votedRule lo s s := by
  by_cases hc : above s s < below s s
  · have hv : votedRule lo s s = lo := by simp only [votedRule, hc, ↓reduceIte]
    rw [hv]
    have hb : below s s ≤ below (issue γ lo s) (issue γ lo s) := by
      rw [below_issue γ lo (issue γ lo s) s hγ hlo0]
      unfold below
      exact Finset.sum_le_sum (fun i hi =>
        below_le_issue γ lo s i hγ hlo1 (Finset.mem_filter.1 hi).2)
    have ha : above (issue γ lo s) (issue γ lo s) ≤ above s s := by
      rw [above_issue γ lo (issue γ lo s) s hγ hlo0]
      unfold above
      exact Finset.sum_le_sum (fun i hi =>
        issue_le_above γ lo s i hγ hlo1 (Finset.mem_filter.1 hi).2)
    have hc' : above (issue γ lo s) (issue γ lo s) < below (issue γ lo s) (issue γ lo s) := by
      linarith
    simp only [votedRule, hc', ↓reduceIte]
  · have hv : votedRule lo s s = 1 := by simp only [votedRule, hc, ↓reduceIte]
    rw [hv, issue_one γ s hγ, hv]

/-- **Votes weighted by shares: the voted rule never changes either.** -/
theorem vote_constant_share_weighted [Nonempty I] (γ lo : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (t : ℕ) :
    votedRule lo (votedPath γ lo id s0 t) (votedPath γ lo id s0 t) = votedRule lo s0 s0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    exact share_weighted_step γ lo _ hγ hlo0 hlo1

/-- **The voted path is a fixed-rule path.** -/
theorem voted_closed_form [Nonempty I] (γ lo : ℝ) (w s0 : I → ℝ) (hγ : 0 ≤ γ) (hlo0 : 0 ≤ lo)
    (t : ℕ) (i : I) :
    votedPath γ lo (fun _ => w) s0 t i - 1 / (Fintype.card I : ℝ)
      = rho γ (votedRule lo w s0) ^ t * (s0 i - 1 / (Fintype.card I : ℝ)) := by
  induction t with
  | zero => simp [votedPath]
  | succ t ih =>
    have hv := vote_constant_fixed_weights γ lo w s0 hγ hlo0 t
    show issue γ (votedRule lo w (votedPath γ lo (fun _ => w) s0 t))
        (votedPath γ lo (fun _ => w) s0 t) i - 1 / (Fintype.card I : ℝ) = _
    rw [hv, issue_dev γ _ _ i hγ, ih, pow_succ]
    ring

/-! ### The example: one vote per household mixes, share-weighted votes freeze -/

/-- Shares `(3/5, 1/5, 1/5)`. -/
def ex : Fin 3 → ℝ := ![3/5, 1/5, 1/5]

theorem per_head_mixes : above (fun _ => (1 : ℝ)) ex < below (fun _ => (1 : ℝ)) ex := by
  unfold above below ex
  simp only [Finset.sum_filter, Fin.sum_univ_three, Fintype.card_fin]
  norm_num

theorem share_weighted_freezes : below ex ex < above ex ex := by
  unfold above below ex
  simp only [Finset.sum_filter, Fin.sum_univ_three, Fintype.card_fin]
  norm_num

/-- **Under share-weighted voting the distribution `(3/5, 1/5, 1/5)` never changes.** -/
theorem share_weighted_frozen (γ lo : ℝ) (hγ : 0 ≤ γ) (t : ℕ) : votedPath γ lo id ex t = ex := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hv : votedRule lo ex ex = 1 := by
      simp only [votedRule, not_lt.2 share_weighted_freezes.le, ↓reduceIte]
    show issue γ (votedRule lo (votedPath γ lo id ex t) (votedPath γ lo id ex t))
        (votedPath γ lo id ex t) = ex
    rw [ih]
    rw [hv, issue_one γ ex hγ]

/-- Connect witness (Stage 882): `issue_simplex` at two households, `γ = 1`,
`λ = 1 / 2`, concentrated shares `![1, 0]`: the issued shares are a
distribution and household 1 receives exactly the grant part `1 / 8`. -/
theorem witness_issue_simplex :
    Simplex (issue 1 (1 / 2) ![1, 0]) ∧ issue 1 (1 / 2) ![1, 0] 1 = 1 / 8 := by
  refine ⟨issue_simplex 1 (1 / 2) ![1, 0] (by norm_num) (by norm_num) (by norm_num)
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩
  norm_num [issue]

/-- Connect NEGATIVE (Stage 882): dropping the named hypothesis `hl1`
(`λ ≤ 1`) in the same model breaks `issue_simplex`: at `λ = 2` household 1's
issued share is `-1 / 4`, so the result is not a distribution. -/
theorem issue_simplex_NEGATIVE : ¬ Simplex (issue 1 2 ![1, 0]) := by
  intro h
  have h1 := h.1 1
  norm_num [issue] at h1

end VotedOwnership

end

#print axioms VotedOwnership.issue_simplex
#print axioms VotedOwnership.issue_dev
#print axioms VotedOwnership.rule_is_optimal
#print axioms VotedOwnership.share_step
#print axioms VotedOwnership.impatient_share_vanishes
#print axioms VotedOwnership.equal_part_positive
#print axioms VotedOwnership.low_beats_iff
#print axioms VotedOwnership.high_beats_iff
#print axioms VotedOwnership.vote_constant_fixed_weights
#print axioms VotedOwnership.vote_constant_share_weighted
#print axioms VotedOwnership.voted_closed_form
#print axioms VotedOwnership.per_head_mixes
#print axioms VotedOwnership.share_weighted_frozen
#print axioms VotedOwnership.witness_issue_simplex
#print axioms VotedOwnership.issue_simplex_NEGATIVE

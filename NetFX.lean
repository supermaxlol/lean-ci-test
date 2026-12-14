import ShockIncidence

/-! Stage 813 : the project's net foreign-exchange contribution under ownership and under debt.

Per state `s` (probability `π s`), all in foreign units: export receipts `FXR s`, imported running inputs `FXI s`,
and the foreign earnings forgone by not using the same resources otherwise, `FXO s ≥ 0` (zero for genuinely stranded
energy). The project's gross foreign surplus is `G s = FXR s − FXI s`. Following the paper (§10.1),
`NFX = FXR − FXI − FXF − FXO`, where `FXF` is what the foreign financier takes out:

* foreign ownership share `β ∈ [0, 1]`: `FXF s = β · max (G s) 0` (a share of the distributable surplus);
* foreign debt service `F ≥ 0` per period: `FXF s = F` in every state.

(i)   `nfx_own_eq`, `nfx_own_nonneg_iff`: in states with `G ≥ 0`, `NFX_own = (1 − β) G − FXO`, which is nonnegative
      exactly when the forgone earnings are at most the domestically retained surplus.
(ii)  `stranded_own`, `stranded_debt_neg_iff`: with stranded energy (`FXO = 0`) ownership never drains foreign
      exchange in a state with `G ≥ 0`; debt drains it exactly in the states with `G < F`.
(iii) `own_minus_debt`, `low_state_better`, `high_state_worse`: `NFX_own − NFX_debt = F − β max G 0`, so ownership adds
      more foreign exchange exactly in the states with `β max G 0 < F` (the bad states) and less in the good ones.
(iv)  `equal_expected`: when the foreign financier is paid the same in expectation, `β E[max G 0] = F`, the expected
      contribution is the same; the difference is which states carry the outflow.
(v)   `min_share`, `retention`: a foreign investor who requires expected receipts `Q > 0` joins with the least share
      `β* = Q / E[max G 0]`, feasible exactly when `Q ≤ E[max G 0]`, and the expected surplus retained at home is
      `E[max G 0] − Q`.

Sharp: the exchange rate and foreign prices are given (810 takes `e` as exogenous too); `FXO` must be measured
against a stated alternative; economy-wide welfare is not claimed (paper §10.2). -/
noncomputable section

namespace NetFX
open ShockIncidence

variable {S : Type*} [Fintype S]

def nfxOwn (β G O : ℝ) : ℝ := G - β * max G 0 - O
def nfxDebt (F G O : ℝ) : ℝ := G - F - O

theorem nfx_own_eq {β G O : ℝ} (hG : 0 ≤ G) : nfxOwn β G O = (1 - β) * G - O := by
  unfold nfxOwn; rw [max_eq_left hG]; ring

theorem nfx_own_nonneg_iff {β G O : ℝ} (hG : 0 ≤ G) : 0 ≤ nfxOwn β G O ↔ O ≤ (1 - β) * G := by
  rw [nfx_own_eq hG]; constructor <;> intro h <;> linarith

theorem stranded_own {β G : ℝ} (hβ1 : β ≤ 1) (hG : 0 ≤ G) : 0 ≤ nfxOwn β G 0 := by
  rw [nfx_own_eq hG]; nlinarith

theorem stranded_debt_neg_iff (F G : ℝ) : nfxDebt F G 0 < 0 ↔ G < F := by
  unfold nfxDebt; constructor <;> intro h <;> linarith

theorem own_minus_debt (β F G O : ℝ) : nfxOwn β G O - nfxDebt F G O = F - β * max G 0 := by
  unfold nfxOwn nfxDebt; ring

theorem low_state_better {β F G O : ℝ} (h : β * max G 0 < F) : nfxDebt F G O < nfxOwn β G O := by
  have := own_minus_debt β F G O; linarith

theorem high_state_worse {β F G O : ℝ} (h : F ≤ β * max G 0) : nfxOwn β G O ≤ nfxDebt F G O := by
  have := own_minus_debt β F G O; linarith

theorem equal_expected {π G O : S → ℝ} {β F : ℝ} (hπ : ∑ s, π s = 1)
    (h : β * E π (fun s => max (G s) 0) = F) :
    E π (fun s => nfxOwn β (G s) (O s)) = E π (fun s => nfxDebt F (G s) (O s)) := by
  unfold E nfxOwn nfxDebt
  have hF : ∑ s, π s * F = F := by rw [← Finset.sum_mul, hπ, one_mul]
  have hβ : ∑ s, π s * (β * max (G s) 0) = β * ∑ s, π s * max (G s) 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
  unfold E at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hβ, hF, h]

theorem min_share {Q M : ℝ} (hM : 0 < M) : Q / M * M = Q ∧ (Q / M ≤ 1 ↔ Q ≤ M) :=
  ⟨div_mul_cancel₀ Q hM.ne', div_le_one hM⟩

theorem min_share_least {Q M β : ℝ} (hM : 0 < M) (h : Q ≤ β * M) : Q / M ≤ β := by
  rw [div_le_iff₀ hM]; exact h

theorem retention {Q M : ℝ} (hM : 0 < M) : (1 - Q / M) * M = M - Q := by
  field_simp

#print axioms NetFX.nfx_own_eq
#print axioms NetFX.nfx_own_nonneg_iff
#print axioms NetFX.stranded_own
#print axioms NetFX.stranded_debt_neg_iff
#print axioms NetFX.own_minus_debt
#print axioms NetFX.low_state_better
#print axioms NetFX.high_state_worse
#print axioms NetFX.equal_expected
#print axioms NetFX.min_share
#print axioms NetFX.min_share_least
#print axioms NetFX.retention

end NetFX

import Mathlib

/-! Stage 814 : imported hardware, replaced as it becomes obsolete, and the foreign-exchange balance.

Per unit of installed capacity and per period, in foreign units: export receipts `p`, imported running inputs `o`,
hardware bought abroad at cost `c > 0` per unit and replaced at the obsolescence rate `δ ∈ [0, 1]` (Stage 812:
replacement `δ c` per period keeps capacity constant), and forgone foreign earnings `f ≥ 0`. The foreign investor who
pays for the hardware is repaid out of a share `β` of the surplus `m = p − o − δ c` and requires the cost back over
`T > 0` periods without any interest: receipts `c / T` per period per unit.

(i)   `surplus_anti`: the sustainable foreign surplus `m` falls with obsolescence and with the hardware price.
(ii)  `share_star`, `share_least`: the least foreign share that repays the hardware is `β* = (c / T) / m`
      (for `m > 0`), feasible exactly when `c / T ≤ m`; it rises with `δ` (`share_mono_delta`).
(iii) `home_retained`: at `β*` the surplus kept at home is `m − c / T` per unit.
(iv)  `nfx_pos_iff`: the project adds foreign exchange net of the hardware cycle, the investor and the forgone
      alternative exactly when `p − o − δ c − c / T > f`.
(v)   `example_site`: receipts 1, running inputs 0.2, hardware 1.5 replaced at 30 % a period, repaid over 5 periods,
      no export alternative: surplus 0.35, foreign share 6/7 (≈ 0.857), home keeps 0.05 per unit; at 40 %
      obsolescence the surplus 0.2 cannot repay the hardware over 5 periods.

Sharp: prices are constant over the cycle; the investor's horizon `T` stands for its required payback (a time
preference, not an interest rate on a loan). -/
noncomputable section

namespace ImportedCapital

def m (p o δ c : ℝ) : ℝ := p - o - δ * c

theorem surplus_anti {p o δ δ' c c' : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ') (h1 : δ ≤ δ') (h2 : c ≤ c') :
    m p o δ' c' ≤ m p o δ c := by
  unfold m; nlinarith

theorem share_star {p o δ c T : ℝ} (hm : 0 < m p o δ c) :
    c / T / m p o δ c * m p o δ c = c / T ∧ (c / T / m p o δ c ≤ 1 ↔ c / T ≤ m p o δ c) :=
  ⟨div_mul_cancel₀ _ hm.ne', div_le_one hm⟩

theorem share_least {p o δ c T β : ℝ} (hm : 0 < m p o δ c) (h : c / T ≤ β * m p o δ c) :
    c / T / m p o δ c ≤ β := by
  rw [div_le_iff₀ hm]; exact h

theorem share_mono_delta {p o δ δ' c T : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (h : δ ≤ δ')
    (hm' : 0 < m p o δ' c) : c / T / m p o δ c ≤ c / T / m p o δ' c := by
  apply div_le_div_of_nonneg_left (div_nonneg hc hT.le) hm'
  unfold m; nlinarith

theorem home_retained {p o δ c T : ℝ} (hm : 0 < m p o δ c) :
    (1 - c / T / m p o δ c) * m p o δ c = m p o δ c - c / T := by
  field_simp

theorem nfx_pos_iff (p o δ c T f : ℝ) : 0 < m p o δ c - c / T - f ↔ f < p - o - δ * c - c / T := by
  unfold m; constructor <;> intro h <;> linarith

theorem example_site :
    m 1 0.2 0.3 1.5 = 0.35 ∧ 1.5 / 5 / m 1 0.2 0.3 1.5 = 6 / 7 ∧ m 1 0.2 0.3 1.5 - 1.5 / 5 = 0.05 ∧
      m 1 0.2 0.4 1.5 < 1.5 / 5 := by
  unfold m; norm_num

#print axioms ImportedCapital.surplus_anti
#print axioms ImportedCapital.share_star
#print axioms ImportedCapital.share_least
#print axioms ImportedCapital.share_mono_delta
#print axioms ImportedCapital.home_retained
#print axioms ImportedCapital.nfx_pos_iff
#print axioms ImportedCapital.example_site


/-- Batch H witness and composition: the site example is tied to the
headlines. At receipts `1`, inputs `1 / 5`, obsolescence `3 / 10`,
hardware `3 / 2` and horizon `5`, `share_star`, `share_least`,
`home_retained` and `nfx_pos_iff` are all applied. -/
theorem site_witness_composition :
    ((3 / 2 / 5) / m 1 (1 / 5) (3 / 10) (3 / 2)) *
        m 1 (1 / 5) (3 / 10) (3 / 2) = 3 / 2 / 5 ∧
      (3 / 2 / 5) / m 1 (1 / 5) (3 / 10) (3 / 2) ≤ 6 / 7 ∧
      (1 - (3 / 2 / 5) / m 1 (1 / 5) (3 / 10) (3 / 2)) *
        m 1 (1 / 5) (3 / 10) (3 / 2) = m 1 (1 / 5) (3 / 10) (3 / 2) - 3 / 2 / 5 ∧
      (0 : ℝ) < m 1 (1 / 5) (3 / 10) (3 / 2) - 3 / 2 / 5 - 0 := by
  have hm : (0 : ℝ) < m 1 (1 / 5) (3 / 10) (3 / 2) := by
    unfold m
    norm_num
  refine ⟨(share_star hm).1, ?_, home_retained hm, ?_⟩
  · refine share_least hm ?_
    unfold m
    norm_num
  · rw [nfx_pos_iff]
    norm_num

/-- Batch H NEGATIVE: dropping positive surplus `0 < m` in the same
imported-capital model, with surplus `-1` no nonnegative foreign share
repays `c / T = 1`. -/
theorem no_repaying_share_without_surplus_NEGATIVE :
    ¬ ∃ β : ℝ, 0 ≤ β ∧ (1 : ℝ) / 1 ≤ β * m 0 0 1 1 := by
  rintro ⟨β, hβ, hrep⟩
  unfold m at hrep
  norm_num at hrep
  nlinarith

#print axioms ImportedCapital.site_witness_composition
#print axioms ImportedCapital.no_repaying_share_without_surplus_NEGATIVE

end ImportedCapital

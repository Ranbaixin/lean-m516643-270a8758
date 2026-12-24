module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CampaignResult


theorem forwardChordEstimate (h k s d b f g L : ℝ)
    (hs : 0 < s) (hsk : s ≤ k) (hkh : k ≤ h) (hh : h ≤ 1)
    (hd : 0 < d) (hb : 0 < b)
    (hd2 : d ^ 2 = 1 - 2 * s * h + s ^ 2)
    (hb2 : b ^ 2 = 1 - 2 * s * k + s ^ 2)
    (hf : s * d * f = 1 - d) (hg : s * b * g = 1 - b)
    (hL : s * d * L = h * d - (h - s)) :
    (1 - k ^ 2) ^ 2 * (1 - h ^ 2) * (f - g) ^ 2 ≤ 8 * (h - k) ^ 2 * L := by
  have hsh : s ≤ h := hsk.trans hkh
  have hhpos : 0 < h := hs.trans_le hsh
  have hkpos : 0 < k := hs.trans_le hsk
  have hkone : k ≤ 1 := hkh.trans hh
  have hr : 0 ≤ 1 - h ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1 + h by linarith)]
  have hkr : 0 ≤ 1 - k ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkone) (show 0 ≤ 1 + k by linarith)]
  have hbd : d ^ 2 ≤ b ^ 2 := by
    nlinarith only [hd2, hb2, mul_nonneg hs.le (sub_nonneg.mpr hkh)]
  have hdb : d ≤ b := by
    apply le_of_not_gt
    intro hlt
    have hp := mul_pos (sub_pos.mpr hlt) (add_pos hd hb)
    nlinarith only [hp, hbd]
  have hcoef : s * d * b * (f - g) = b - d := by
    calc
      _ = b * (s * d * f) - d * (s * b * g) := by ring
      _ = _ := by rw [hf, hg]; ring
  have hfg : 0 ≤ f - g := by
    apply le_of_not_gt
    intro hlt
    have hp := mul_neg_of_pos_of_neg (mul_pos (mul_pos hs hd) hb) hlt
    linarith only [hp, hcoef, hdb]
  have hscale : s * (b * (d + b) * (d * (f - g))) = s * (2 * (h - k)) := by
    calc
      _ = (d + b) * (s * d * b * (f - g)) := by ring
      _ = b ^ 2 - d ^ 2 := by rw [hcoef]; ring
      _ = _ := by rw [hb2, hd2]; ring
  have hfactor : b * (d + b) * (d * (f - g)) = 2 * (h - k) := by
    have hz : s * (b * (d + b) * (d * (f - g)) - 2 * (h - k)) = 0 := by
      rw [mul_sub, hscale, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hs))
  have hbase : 1 - k ^ 2 ≤ b * (d + b) := by
    nlinarith only [hb2, sq_nonneg (k - s), mul_nonneg hb.le hd.le]
  have hweighted : (1 - k ^ 2) * (d * (f - g)) ≤ 2 * (h - k) := by
    calc
      _ ≤ b * (d + b) * (d * (f - g)) :=
        mul_le_mul_of_nonneg_right hbase (mul_nonneg hd.le hfg)
      _ = _ := hfactor
  have hdiff : (h * d) ^ 2 - (h - s) ^ 2 = (1 - h ^ 2) * s * (2 * h - s) := by
    calc
      _ = h ^ 2 * d ^ 2 - (h - s) ^ 2 := by ring
      _ = _ := by rw [hd2]; ring
  have htwo : 0 ≤ 2 * h - s := by linarith only [hsh, hhpos]
  have hax : h - s ≤ h * d := by
    apply le_of_not_gt
    intro hlt
    have hsum : 0 < (h - s) + h * d := by
      linarith only [hlt, mul_nonneg hhpos.le hd.le]
    have hp := mul_pos (sub_pos.mpr hlt) hsum
    have hq := mul_nonneg (mul_nonneg hr hs.le) htwo
    nlinarith only [hdiff, hp, hq]
  have hL0 : 0 ≤ L := by
    apply le_of_not_gt
    intro hlt
    have hp := mul_neg_of_pos_of_neg (mul_pos hs hd) hlt
    nlinarith only [hp, hL, hax]
  have hscaleL : s * (d * L * (h * d + (h - s))) =
      s * ((1 - h ^ 2) * (2 * h - s)) := by
    calc
      _ = (s * d * L) * (h * d + (h - s)) := by ring
      _ = (h * d) ^ 2 - (h - s) ^ 2 := by rw [hL]; ring
      _ = _ := by rw [hdiff]; ring
  have hfactL : d * L * (h * d + (h - s)) = (1 - h ^ 2) * (2 * h - s) := by
    have hz : s * (d * L * (h * d + (h - s)) - (1 - h ^ 2) * (2 * h - s)) = 0 := by
      rw [mul_sub, hscaleL, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hs))
  have hrad : 1 - h ^ 2 ≤ 2 * d ^ 2 * L := by
    have hchain : h * (1 - h ^ 2) ≤ h * (2 * d ^ 2 * L) := by
      calc
        _ = (1 - h ^ 2) * h := by ring
        _ ≤ (1 - h ^ 2) * (2 * h - s) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsh]) hr
        _ = d * L * (h * d + (h - s)) := hfactL.symm
        _ ≤ d * L * (2 * h * d) :=
          mul_le_mul_of_nonneg_left (by linarith only [hax]) (mul_nonneg hd.le hL0)
        _ = _ := by ring
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge hchain) (mul_lt_mul_of_pos_left hlt hhpos)
  have hleft : 0 ≤ (1 - k ^ 2) * (d * (f - g)) :=
    mul_nonneg hkr (mul_nonneg hd.le hfg)
  have hright : 0 ≤ 2 * (h - k) := by linarith only [hkh]
  have hsq : ((1 - k ^ 2) * (d * (f - g))) ^ 2 ≤ (2 * (h - k)) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hweighted) (add_nonneg hright hleft)]
  have htotal : d ^ 2 * ((1 - k ^ 2) ^ 2 * (1 - h ^ 2) * (f - g) ^ 2) ≤
      d ^ 2 * (8 * (h - k) ^ 2 * L) := by
    calc
      _ = ((1 - k ^ 2) * (d * (f - g))) ^ 2 * (1 - h ^ 2) := by ring
      _ ≤ (2 * (h - k)) ^ 2 * (1 - h ^ 2) := mul_le_mul_of_nonneg_right hsq hr
      _ ≤ (2 * (h - k)) ^ 2 * (2 * d ^ 2 * L) :=
        mul_le_mul_of_nonneg_left hrad (sq_nonneg _)
      _ = _ := by ring
  apply le_of_not_gt
  intro hlt
  exact (not_lt_of_ge htotal) (mul_lt_mul_of_pos_left hlt (pow_pos hd 2))

private theorem weberSqLe {a b : ℝ} (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply le_of_not_gt
  intro h
  have hp := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (hb.trans_lt h) hb)
  nlinarith only [hab, hp]

private theorem weberLossFactor {s h d L : ℝ} (hs : 0 < s)
    (hd : d ^ 2 = 1 - 2 * s * h + s ^ 2)
    (hL : s * d * L = h * d - (h - s)) :
    d * L * (h * d + (h - s)) = (1 - h ^ 2) * (2 * h - s) := by
  apply mul_left_cancel₀ hs.ne'
  calc
    _ = (s * d * L) * (h * d + (h - s)) := by ring
    _ = h ^ 2 * d ^ 2 - (h - s) ^ 2 := by rw [hL]; ring
    _ = _ := by rw [hd]; ring

private theorem weberForwardLoss {s h d f L : ℝ} (hs : 0 < s) (hsh : s ≤ h)
    (hd : 0 < d) (hr : 0 ≤ 1 - h ^ 2)
    (hd2 : d ^ 2 = 1 - 2 * s * h + s ^ 2)
    (hf : s * d * f = 1 - d) (hL : s * d * L = h * d - (h - s)) :
    0 ≤ L ∧ L ≤ 1 ∧ 1 - h ^ 2 ≤ 2 * d ^ 2 * L ∧ d ≤ 1 ∧ 0 ≤ f := by
  have hh : 0 < h := hs.trans_le hsh
  have ht : 0 ≤ 2 * h - s := by linarith only [hh, hsh]
  have hd1 : d ≤ 1 := by
    apply weberSqLe (by norm_num)
    nlinarith only [hd2, mul_nonneg hs.le ht]
  have hf0 : 0 ≤ f := by
    apply le_of_not_gt
    intro hn
    have hp := mul_neg_of_pos_of_neg (mul_pos hs hd) hn
    linarith only [hp, hf, hd1]
  have hfac := weberLossFactor hs hd2 hL
  have hsum : 0 < h * d + (h - s) :=
    add_pos_of_pos_of_nonneg (mul_pos hh hd) (sub_nonneg.mpr hsh)
  have hL0 : 0 ≤ L := by
    apply le_of_not_gt
    intro hn
    have hp := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd hn) hsum
    nlinarith only [hp, hfac, mul_nonneg hr ht]
  have hax : h - s ≤ h * d := by
    linarith only [hL, mul_nonneg (mul_nonneg hs.le hd.le) hL0]
  have hform : L = 1 - (h - s) * f := by
    apply mul_left_cancel₀ (mul_pos hs hd).ne'
    linarith only [hL, congrArg (fun q : ℝ => (h - s) * q) hf]
  refine ⟨hL0, ?_, ?_, hd1, hf0⟩
  · rw [hform]
    linarith only [mul_nonneg (sub_nonneg.mpr hsh) hf0]
  · have hchain : h * (1 - h ^ 2) ≤ h * (2 * d ^ 2 * L) := by
      calc
        _ = (1 - h ^ 2) * h := by ring
        _ ≤ (1 - h ^ 2) * (2 * h - s) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsh]) hr
        _ = d * L * (h * d + (h - s)) := hfac.symm
        _ ≤ d * L * (2 * h * d) :=
          mul_le_mul_of_nonneg_left (by linarith only [hax]) (mul_nonneg hd.le hL0)
        _ = _ := by ring
    exact le_of_mul_le_mul_left hchain hh

private theorem weberRearLoss {s h d L : ℝ} (hs : 0 < s) (hh : h ≤ 0)
    (hd : 0 < d) (hr : 0 ≤ 1 - h ^ 2)
    (hd2 : d ^ 2 = 1 - 2 * s * h + s ^ 2)
    (hL : s * d * L = h * d - (h - s)) :
    0 ≤ L ∧ L ≤ 1 - h ^ 2 ∧ 1 ≤ d := by
  have hd1 : 1 ≤ d := by
    apply weberSqLe hd.le
    nlinarith only [hd2, mul_nonneg hs.le (neg_nonneg.mpr hh), sq_nonneg s]
  have hq : 0 < s - 2 * h := by linarith only [hs, hh]
  have hden : s - 2 * h ≤ s - h - h * d := by
    linarith only [mul_nonneg (neg_nonneg.mpr hh) (sub_nonneg.mpr hd1)]
  have hden0 := hq.trans_le hden
  have hD : s - 2 * h ≤ d * (s - h - h * d) := by
    linarith only [hden, mul_nonneg (sub_nonneg.mpr hd1) hden0.le]
  have hD0 := hq.trans_le hD
  have hfac : L * (d * (s - h - h * d)) = (1 - h ^ 2) * (s - 2 * h) := by
    linarith only [weberLossFactor hs hd2 hL]
  refine ⟨?_, ?_, hd1⟩
  · apply le_of_not_gt
    intro hn
    have hp := mul_neg_of_neg_of_pos hn hD0
    nlinarith only [hp, hfac, mul_nonneg hr hq.le]
  · exact le_of_mul_le_mul_right
      (hfac.le.trans (mul_le_mul_of_nonneg_left hD hr)) hD0

private theorem weberCoeffOrder {s h k d b f g : ℝ} (hs : 0 < s) (hk : k ≤ h)
    (hd : 0 < d) (hb : 0 < b)
    (hd2 : d ^ 2 = 1 - 2 * s * h + s ^ 2)
    (hb2 : b ^ 2 = 1 - 2 * s * k + s ^ 2)
    (hf : s * d * f = 1 - d) (hg : s * b * g = 1 - b) : g ≤ f := by
  have hdb : d ≤ b := by
    apply weberSqLe hb.le
    nlinarith only [hd2, hb2, mul_nonneg hs.le (sub_nonneg.mpr hk)]
  have hcoef : s * d * b * (f - g) = b - d := by
    calc
      _ = b * (s * d * f) - d * (s * b * g) := by ring
      _ = _ := by rw [hf, hg]; ring
  apply le_of_not_gt
  intro hn
  have hp := mul_neg_of_pos_of_neg (mul_pos (mul_pos hs hd) hb) (sub_neg.mpr hn)
  linarith only [hp, hcoef, hdb]

private theorem weberSite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e u : E) (s : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hs : 0 ≤ s) :
    let h := @inner ℝ E _ u e
    let d := ‖u - s • e‖
    let b := u - h • e
    1 - s ≤ d ∧ |1 - d| ≤ s ∧ d ^ 2 = 1 - 2 * s * h + s ^ 2 ∧
      ‖b‖ ^ 2 = 1 - h ^ 2 ∧ @inner ℝ E _ b e = 0 ∧ h ≤ 1 := by
  dsimp only
  have hse : ‖s • e‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs, he, mul_one]
  have ha := abs_norm_sub_norm_le u (u - s • e)
  rw [hu, sub_sub_cancel, hse] at ha
  refine ⟨by linarith only [(abs_le.mp ha).2], ha, ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_sq_real, hu, hse, real_inner_smul_right]
    ring
  · rw [norm_sub_sq_real, hu, norm_smul, Real.norm_eq_abs, he, mul_one,
      real_inner_smul_right, sq_abs]
    ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  · have hi := abs_real_inner_le_norm u e
    rw [hu, he, mul_one] at hi
    exact (le_abs_self _).trans hi

private theorem weberRearTerm {R V r f g d b : ℝ}
    (hR : 0 ≤ R) (hV : 0 ≤ V) (hr : 0 ≤ r) (hRd : R ≤ d) (hRb : R ≤ b)
    (hf : |f| * d ≤ 1) (hg : |g| * b ≤ 1) (hRV : R ^ 2 ≤ 2 * V ^ 2) :
    R ^ 2 * (|f - g| * r) ≤ 3 * r * V := by
  have hab : |f - g| ≤ |f| + |g| := by
    simpa only [Real.norm_eq_abs] using (norm_sub_le f g)
  have hfg : |f - g| * R ≤ 2 := by
    calc
      _ ≤ (|f| + |g|) * R := mul_le_mul_of_nonneg_right hab hR
      _ = |f| * R + |g| * R := by ring
      _ ≤ 2 := by
        linarith only [(mul_le_mul_of_nonneg_left hRd (abs_nonneg f)).trans hf,
          (mul_le_mul_of_nonneg_left hRb (abs_nonneg g)).trans hg]
  have hRV' : 2 * R ≤ 3 * V := by
    apply weberSqLe (by linarith only [hV])
    nlinarith only [hRV, sq_nonneg V]
  calc
    _ = (|f - g| * R) * (R * r) := by ring
    _ ≤ 2 * (R * r) := mul_le_mul_of_nonneg_right hfg (mul_nonneg hR hr)
    _ = (2 * R) * r := by ring
    _ ≤ (3 * V) * r := mul_le_mul_of_nonneg_right hRV' hr
    _ = _ := by ring

private theorem weberAxialBudget {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e H : E} {U q : ℝ} (he : ‖e‖ = 1)
    (horth : @inner ℝ E _ e H = 0) (hU : 0 ≤ U) (hB : q ^ 2 + U ≤ 4)
    (hH : ‖H‖ ^ 2 ≤ q ^ 2 * U) : ‖(2 - U) • e + H‖ ≤ 2 := by
  apply weberSqLe (by norm_num)
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one,
    real_inner_smul_left, horth, sq_abs]
  nlinarith only [hH, mul_nonneg (sub_nonneg.mpr hB) hU]

theorem restrictedWeberVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x y z w : E) (p s : ℝ)
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hsum : x + y + z + w = (2 * p) • e)
    (hs : 0 ≤ s) (hsp : s ≤ p) (hp : p < 1)
    (hxy : @inner ℝ E _ y e ≤ @inner ℝ E _ x e)
    (hyz : @inner ℝ E _ z e ≤ @inner ℝ E _ y e)
    (hsz : s ≤ @inner ℝ E _ z e) (hz1 : @inner ℝ E _ z e < 1)
    (hw0 : @inner ℝ E _ w e ≤ 0)
    (hclose :
      let h : E → ℝ := fun u => @inner ℝ E _ u e
      (5 / 3 : ℝ) * (h x - h z) + 2 * (h y - h z) + 3 * ‖w - h w • e‖ ≤
        (-h w) * (1 - (h z) ^ 2)) :
    let N : E → E := fun u => (‖u - s • e‖⁻¹ : ℝ) • (u - s • e)
    ‖N x + N y + N z + N w - (2 * (p - s)) • e‖ ≤ 2 * s := by
  dsimp only
  by_cases hs0 : s = 0
  · subst s
    simp [hx, hy, hz, hw, hsum]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  let h : E → ℝ := fun u => @inner ℝ E _ u e
  let b : E → E := fun u => u - h u • e
  let d : E → ℝ := fun u => ‖u - s • e‖
  let f : E → ℝ := fun u => (1 - d u) / (s * d u)
  let L : E → ℝ := fun u => 1 - (h u - s) * f u
  let U : ℝ := L x + L y + L z + L w
  let K : ℝ := 1 - (h z) ^ 2
  let R : ℝ := ‖b z‖
  let V : ℝ := Real.sqrt U
  let H : E := (f x - f z) • b x + (f y - f z) • b y + (f w - f z) • b w
  have hfront : s ≤ h z := hsz
  have hkx : h z ≤ h x := hyz.trans hxy
  have hky : h z ≤ h y := hyz
  have hback : h w ≤ 0 := hw0
  have hkl : 0 < K := by
    change 0 < 1 - (h z) ^ 2
    have hkpos := hspos.trans_le hfront
    have hkone : h z < 1 := hz1
    nlinarith only [mul_pos (sub_pos.mpr hkone) (show 0 < 1 + h z by linarith only [hkpos])]
  have site (u : E) (hu : ‖u‖ = 1) :
      1 - s ≤ d u ∧ |1 - d u| ≤ s ∧ (d u) ^ 2 = 1 - 2 * s * h u + s ^ 2 ∧
        ‖b u‖ ^ 2 = 1 - (h u) ^ 2 ∧ @inner ℝ E _ (b u) e = 0 ∧ h u ≤ 1 :=
    weberSite e u s he hu hs
  have hd (u : E) (hu : ‖u‖ = 1) : 0 < d u :=
    (show 0 < 1 - s by linarith only [hsp, hp]).trans_le (site u hu).1
  have hd2 (u : E) (hu : ‖u‖ = 1) : (d u) ^ 2 = 1 - 2 * s * h u + s ^ 2 :=
    (site u hu).2.2.1
  have hb2 (u : E) (hu : ‖u‖ = 1) : ‖b u‖ ^ 2 = 1 - (h u) ^ 2 :=
    (site u hu).2.2.2.1
  have hrad (u : E) (hu : ‖u‖ = 1) : 0 ≤ 1 - (h u) ^ 2 := by
    rw [← hb2 u hu]
    exact sq_nonneg _
  have hf (u : E) (hu : ‖u‖ = 1) : s * d u * f u = 1 - d u := by
    change s * d u * ((1 - d u) / (s * d u)) = 1 - d u
    rw [mul_comm (s * d u), div_mul_cancel₀ _ (mul_pos hspos (hd u hu)).ne']
  have hL (u : E) (hu : ‖u‖ = 1) : s * d u * L u = h u * d u - (h u - s) := by
    dsimp only [L]
    linarith only [congrArg (fun q : ℝ => (h u - s) * q) (hf u hu)]
  have hforward (u : E) (hu : ‖u‖ = 1) (hfu : s ≤ h u) :
      0 ≤ L u ∧ L u ≤ 1 ∧ 1 - (h u) ^ 2 ≤ 2 * (d u) ^ 2 * L u ∧
        d u ≤ 1 ∧ 0 ≤ f u :=
    weberForwardLoss hspos hfu (hd u hu) (hrad u hu) (hd2 u hu) (hf u hu) (hL u hu)
  obtain ⟨lx0, lx1, _lxr, _lxd, _lxf⟩ := hforward x hx (hfront.trans hkx)
  obtain ⟨ly0, ly1, _lyr, _lyd, lyf⟩ := hforward y hy (hfront.trans hky)
  obtain ⟨lz0, lz1, lzr, lzd, lzf⟩ := hforward z hz hfront
  obtain ⟨lw0, lw1, lwd⟩ := weberRearLoss hspos hback (hd w hw) (hrad w hw) (hd2 w hw) (hL w hw)
  have lossOrder (a c : E) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
      (hca : h c ≤ h a) (hsc : s ≤ h c) (hfc : 0 ≤ f c) : L a ≤ L c := by
    have hfa := weberCoeffOrder hspos hca (hd a ha) (hd c hc)
      (hd2 a ha) (hd2 c hc) (hf a ha) (hf c hc)
    have hm := mul_le_mul (sub_le_sub_right hca s) hfa hfc (sub_nonneg.mpr (hsc.trans hca))
    dsimp only [L]
    linarith only [hm]
  have hlxy := lossOrder x y hx hy hxy (hfront.trans hky) lyf
  have hlyz := lossOrder y z hy hz hky hfront lzf
  have hU0 : 0 ≤ U := by
    dsimp only [U]
    linarith only [lx0, ly0, lz0, lw0]
  have hUx : 3 * L x ≤ U := by
    dsimp only [U]
    linarith only [hlxy, hlyz, lw0]
  have hUy : 2 * L y ≤ U := by
    dsimp only [U]
    linarith only [lx0, hlyz, lw0]
  have hUz : L z ≤ U := by
    dsimp only [U]
    linarith only [lx0, ly0, lw0]
  have hbudget : (h w) ^ 2 + U ≤ 4 := by
    dsimp only [U]
    linarith only [lx1, ly1, lz1, lw1]
  have hV0 : 0 ≤ V := Real.sqrt_nonneg U
  have hV2 : V ^ 2 = U := Real.sq_sqrt hU0
  have hR2 : R ^ 2 = K := hb2 z hz
  have hR0 : 0 ≤ R := norm_nonneg _
  have hKU : K ≤ 2 * U := by
    have hdzz : (d z) ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lzd)
        (show 0 ≤ 1 + d z by linarith only [(hd z hz).le])]
    change 1 - (h z) ^ 2 ≤ 2 * U
    linarith only [lzr, hUz, mul_nonneg (sub_nonneg.mpr hdzz) lz0]
  have hRd : R ≤ d z := by
    apply weberSqLe (hd z hz).le
    have hRraw : R ^ 2 = 1 - (h z) ^ 2 := hb2 z hz
    nlinarith only [hRraw, hd2 z hz, sq_nonneg (h z - s)]
  have hRw : R ≤ d w := by
    apply le_trans _ lwd
    apply weberSqLe (by norm_num)
    have hRraw : R ^ 2 = 1 - (h z) ^ 2 := hb2 z hz
    nlinarith only [hRraw, sq_nonneg (h z)]
  have hterm (a : E) (ha : ‖a‖ = 1) (hka : h z ≤ h a) :
      (K * ‖(f a - f z) • b a‖) ^ 2 ≤ 8 * (h a - h z) ^ 2 * L a := by
    have hh1 : h a ≤ 1 := (site a ha).2.2.2.2.2
    have hcore := forwardChordEstimate (h a) (h z) s (d a) (d z) (f a) (f z) (L a)
      hspos hfront hka hh1 (hd a ha) (hd z hz) (hd2 a ha) (hd2 z hz)
      (hf a ha) (hf z hz) (hL a ha)
    have hform : (K * ‖(f a - f z) • b a‖) ^ 2 =
        K ^ 2 * (1 - (h a) ^ 2) * (f a - f z) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hb2 a ha]
      ring
    rw [hform]
    exact hcore
  have hTx : K * ‖(f x - f z) • b x‖ ≤ (5 / 3 : ℝ) * (h x - h z) * V := by
    apply weberSqLe (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hkx)) hV0)
    nlinarith only [hterm x hx hkx, congrArg (fun q : ℝ => (h x - h z) ^ 2 * q) hV2,
      mul_nonneg (sq_nonneg (h x - h z)) (sub_nonneg.mpr hUx),
      mul_nonneg (sq_nonneg (h x - h z)) hU0]
  have hTy : K * ‖(f y - f z) • b y‖ ≤ 2 * (h y - h z) * V := by
    apply weberSqLe (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hky)) hV0)
    nlinarith only [hterm y hy hky, congrArg (fun q : ℝ => (h y - h z) ^ 2 * q) hV2,
      mul_nonneg (sq_nonneg (h y - h z)) (sub_nonneg.mpr hUy)]
  have habsf (a : E) (ha : ‖a‖ = 1) : |f a| * d a ≤ 1 := by
    have hab := congrArg (fun q : ℝ => |q|) (hf a ha)
    change |s * d a * f a| = |1 - d a| at hab
    rw [abs_mul, abs_mul, abs_of_pos hspos, abs_of_pos (hd a ha)] at hab
    apply le_of_mul_le_mul_left _ hspos
    linarith only [hab, (site a ha).2.1]
  have hTw : K * ‖(f w - f z) • b w‖ ≤ 3 * ‖b w‖ * V := by
    have hr : R ^ 2 ≤ 2 * V ^ 2 := by rw [hR2, hV2]; exact hKU
    have hh := weberRearTerm hR0 hV0 (norm_nonneg (b w)) hRw hRd (habsf w hw) (habsf z hz) hr
    simpa only [hR2, norm_smul, Real.norm_eq_abs] using hh
  have htri : ‖H‖ ≤ ‖(f x - f z) • b x‖ + ‖(f y - f z) • b y‖ + ‖(f w - f z) • b w‖ := by
    dsimp only [H]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hclose' : (5 / 3 : ℝ) * (h x - h z) + 2 * (h y - h z) + 3 * ‖b w‖ ≤ (-h w) * K :=
    hclose
  have hH : ‖H‖ ≤ (-h w) * V := by
    apply le_of_mul_le_mul_left _ hkl
    linarith only [mul_le_mul_of_nonneg_left htri hkl.le, hTx, hTy, hTw,
      mul_le_mul_of_nonneg_right hclose' hV0]
  have hHsq : ‖H‖ ^ 2 ≤ (h w) ^ 2 * U := by
    have hpos := mul_nonneg (neg_nonneg.mpr hback) hV0
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (add_nonneg hpos (norm_nonneg H)),
      congrArg (fun q : ℝ => (h w) ^ 2 * q) hV2]
  have horth : @inner ℝ E _ e H = 0 := by
    rw [real_inner_comm H e]
    dsimp only [H]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, (site x hx).2.2.2.2.1, (site y hy).2.2.2.2.1,
      (site w hw).2.2.2.2.1]
    ring
  have hnorm := weberAxialBudget he horth hU0 hbudget hHsq
  have hhsum : h x + h y + h z + h w = 2 * p := by
    have hi := congrArg (fun u : E => @inner ℝ E _ u e) hsum
    change @inner ℝ E _ (x + y + z + w) e = @inner ℝ E _ ((2 * p) • e) e at hi
    rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he] at hi
    change @inner ℝ E _ x e + @inner ℝ E _ y e + @inner ℝ E _ z e + @inner ℝ E _ w e = 2 * p
    linarith only [hi]
  have hbsum : b x + b y + b z + b w = 0 := by
    calc
      _ = x + y + z + w - (h x + h y + h z + h w) • e := by
        dsimp only [b]
        module
      _ = _ := by rw [hsum, hhsum, sub_self]
  have hHref : H = f x • b x + f y • b y + f z • b z + f w • b w := by
    calc
      _ = f x • b x + f y • b y + f z • b z + f w • b w - f z • (b x + b y + b z + b w) := by
        dsimp only [H]
        module
      _ = _ := by rw [hbsum, smul_zero, sub_zero]
  have hsplit (a : E) (ha : ‖a‖ = 1) :
      (d a)⁻¹ • (a - s • e) = (h a - s * L a) • e + b a + s • (f a • b a) := by
    have hi : (d a)⁻¹ = 1 + s * f a := by
      apply mul_right_cancel₀ (hd a ha).ne'
      rw [inv_mul_cancel₀ (hd a ha).ne']
      linarith only [hf a ha]
    have hb : a - s • e = (h a - s) • e + b a := by
      dsimp only [b]
      module
    rw [hb, hi]
    dsimp only [L]
    module
  change ‖(d x)⁻¹ • (x - s • e) + (d y)⁻¹ • (y - s • e) +
    (d z)⁻¹ • (z - s • e) + (d w)⁻¹ • (w - s • e) - (2 * (p - s)) • e‖ ≤ 2 * s
  have hT : (d x)⁻¹ • (x - s • e) + (d y)⁻¹ • (y - s • e) +
      (d z)⁻¹ • (z - s • e) + (d w)⁻¹ • (w - s • e) - (2 * (p - s)) • e =
      s • ((2 - U) • e + H) := by
    rw [hsplit x hx, hsplit y hy, hsplit z hz, hsplit w hw]
    calc
      _ = (h x + h y + h z + h w - s * U - 2 * (p - s)) • e +
          (b x + b y + b z + b w) + s • (f x • b x + f y • b y + f z • b z + f w • b w) := by
        dsimp only [U]
        module
      _ = _ := by
        rw [hhsum, hbsum, add_zero, ← hHref]
        module
  rw [hT, norm_smul, Real.norm_of_nonneg hs]
  calc
    _ ≤ s * 2 := mul_le_mul_of_nonneg_left hnorm hs
    _ = _ := by ring

end CampaignResult

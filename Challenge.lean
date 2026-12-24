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
    (1 - k ^ 2) ^ 2 * (1 - h ^ 2) * (f - g) ^ 2 ≤ 8 * (h - k) ^ 2 * L := by sorry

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
    ‖N x + N y + N z + N w - (2 * (p - s)) • e‖ ≤ 2 * s := by sorry

end CampaignResult

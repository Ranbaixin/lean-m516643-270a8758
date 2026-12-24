# A three-forward condition for a four-site Weber inequality

## Formal claim

Let unit vectors x₁ to x₄ in a real inner product space sum to 2pe with e unit. Write hᵢ = ⟨xᵢ,e⟩. Assume 0 ≤ s ≤ p < 1, h₁ ≥ h₂ ≥ h₃ ≥ s, h₃ < 1 and h₄ ≤ 0. If (5/3)(h₁−h₃) + 2(h₂−h₃) + 3‖x₄−h₄e‖ ≤ (−h₄)(1−h₃²), then ‖Σᵢ(xᵢ−se)/‖xᵢ−se‖ − 2(p−s)e‖ ≤ 2s. Taking h₃ ≥ p gives the full segment.

Lean establishes the non-strict bound at each permitted parameter. Strictness, examples, the gradient reformulation and configurations beyond these conditions are outside the formal scope.

## Argument for the stated range

Write xᵢ = hᵢe+yᵢ, so the transverse vectors sum to zero. The case s=0 is immediate. Otherwise put dᵢ = ‖xᵢ−se‖, fᵢ = (1/dᵢ−1)/s and ℓᵢ = (hᵢ−(hᵢ−s)/dᵢ)/s. These distances are positive since s<1. Set U=Σᵢℓᵢ and H=Σᵢ fᵢyᵢ. The vector in the claim divided by s has orthogonal components (2−U)e and H.

The function (h−t)/√(1−2th+t²) has derivative −(1−h²)/(1−2th+t²)^(3/2). Hence all the ℓᵢ are nonnegative and ℓ₄ ≤ 1−h₄². For the forward sites dᵢ ≤ 1 and ℓᵢ=1−(hᵢ−s)fᵢ. Since fᵢ is nonnegative there and increases with hᵢ, we get ℓ₁ ≤ ℓ₂ ≤ ℓ₃ ≤ 1. In particular 4−U ≥ h₄², 3ℓ₁ ≤ U and 2ℓ₂ ≤ U.

For any forward site write h,d,ℓ for its parameters. The chord identity

    (hd)²−(h−s)² = (1−h²)s(2h−s)

gives dℓ(hd+h−s)=(1−h²)(2h−s) and 1−h² ≤ 2d²ℓ, using 0 ≤ h−s ≤ hd and 2h−s ≥ h > 0. Write R²=1−h₃² with R>0. It follows that U≥R²/2.

Subtract f₃ from each coefficient of H. For i=1,2, subtracting the squared distances gives

    0 ≤ dᵢ(fᵢ−f₃) = 2(hᵢ−h₃)/(d₃(dᵢ+d₃)) ≤ 2(hᵢ−h₃)/R².

Multiply by ‖yᵢ‖/dᵢ ≤ √(2ℓᵢ). The bounds above and 2√(2/3) ≤ 5/3 give the first two coefficients in the criterion after factoring out √U/R². For the fourth term |1−dᵢ| ≤ s, d₄ ≥ 1 and d₃ ≥ R imply |f₄−f₃| ≤ 2/R ≤ 3√U/R². By the projection condition ‖H‖ ≤ (−h₄)√U. Thus the squared norm after division by s is at most (2−U)²+h₄²U ≤ 4. This proves the assertion.

The formal proof uses algebraic distance inequalities. The derivative above explains the corresponding elementary estimates. The hypotheses are sufficient. No claim of necessity is made.


## Motivation and related formal work

[Directional cocoercivity of a four-point Fermat–Weber functional](https://mathoverflow.net/questions/516643) by Paradox. The comparison is limited to identified sources and does not establish priority.

- [Related formalization 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000032&version=1). The earlier endpoint and terminal segment use the original hypotheses. Here the pointwise projection criterion gives the entire segment on a restricted class.

- [Related formalization 2](https://github.com/Ranbaixin/lean-m516643-c0318e28/commit/f0f02979509feec1c24eced873c537a0498cec21). The related estimates use antipodal or near-antipodal configurations. The three-forward test has different hypotheses.

## Verified declarations

The list follows the Comparator configuration. See [the signatures](Challenge.lean) and [their proofs](Solution.lean). Each target was replayed locally with Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron.

- `CampaignResult.forwardChordEstimate`
- `CampaignResult.restrictedWeberVector`

## Authorship and scope of review

Prepared with OpenAI Codex. AI assistance covered the mathematics, Lean code, tests and exposition. The human role is direction and the publication decision. See [formalization metadata](formalization.yaml) for model and review details. No independent human peer review is claimed.

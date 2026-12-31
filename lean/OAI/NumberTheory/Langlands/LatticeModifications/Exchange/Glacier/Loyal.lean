module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Wh

/-!
# Asymptotic readings of a chosen plaque

We use as value the coefficient before multiplying by
m! and by -√volume. Along unbounded rational yaw, choose horizontal records;
ask convergence after dividing by the leading growth.
No common yaw between different translates is needed.
The auxiliary function v is just a way to ask for a limit along
some unbounded set.

We need this at the empty seed (unit spectator).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Supply PIT Emission _root_.CategoryTheory DG
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : XP.Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) (c : Seal.Mode)


open Filter
open scoped Topology

def Loyal (w : (x.scene U F m).seed.Obj) (r : ℕ)
    (χ : (x.venue U c F m).C.Obj → ℂ) (value : ℂ) : Prop :=
  ∃ v : ℝ → ℂ, Tendsto v atTop (𝓝 value) ∧
    ∃ᶠ n : ℚ in atTop,
      ∃ Z, ∃ g : Z ⟶ ((x.scene U F m).gen c).obj w,
        Oriel.Wh t U F a m c c w n g ∧
        χ Z - χ (((x.scene U F m).gen c).obj w) = (((n : ℝ)^r : ℝ) : ℂ) * v n

variable {t U F a m c}
variable {w : (x.scene U F m).seed.Obj} {χ : (x.venue U c F m).C.Obj → ℂ} {r : ℕ}
  {value : ℂ}

theorem loyal_of_exact
    (h : ∃ᶠ n : ℚ in atTop,
      ∃ Z, ∃ g : Z ⟶ ((x.scene U F m).gen c).obj w,
        Oriel.Wh t U F a m c c w n g ∧
        χ Z - χ (((x.scene U F m).gen c).obj w) = (n : ℂ)^r * value) :
    Loyal t U F a m c w r χ value :=
  ⟨fun _ => value, tendsto_const_nhds, h.mono fun _ ⟨Z,g,hw,e⟩ =>
    ⟨Z,g,hw, by rw [e]; norm_cast⟩⟩


/-- The constant term on positive yaw need not be the actual reading at zero. -/
theorem loyal_of_affine (hr : r ≠ 0) {b : ℂ}
    (h : ∃ᶠ n : ℚ in atTop,
      ∃ Z, ∃ g : Z ⟶ ((x.scene U F m).gen c).obj w,
        Oriel.Wh t U F a m c c w n g ∧
        χ Z = b + (n : ℂ)^r * value) :
    Loyal t U F a m c w r χ value := by
  let d := χ (((x.scene U F m).gen c).obj w)
  have p : Tendsto (fun t : ℝ => ((t^r)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hr)
  refine ⟨fun t => value + (((t^r)⁻¹ : ℝ) : ℂ) * (b - d),
    by simpa using ((p.ofReal.mul_const (b - d)).const_add value),
    (h.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro n ⟨⟨Z,g,hw,e⟩,hn⟩
  refine ⟨Z,g,hw,?_⟩
  have hnr : (n : ℂ)^r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  rw [e]
  push_cast
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hnr]
  dsimp only [d]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

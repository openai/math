module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameDiffuse
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # Diffuse shifts on the background -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Shadow

variable {k : Type} [Field k]

namespace Shadow.Model.Diffuse
variable {W : Type} {P : Pool W} {d : Model k P} [d.Pencils]
  {I J : Finset P.I} {x y : d.R}

lemma isUnit_shift (h : d.Diffuse J x) (hd : Disjoint J I) (hy : y ∈ d.onWord I) :
    IsUnit (y + x) := by
  let z : Fin 2 → d.R := fun i => if i = 0 then y else 1
  have hm (i) : z i ∈ d.onWord I := by unfold z; split; exact hy; exact one_mem _
  have hc (i j) : Commute (z i) (z j) := by
    unfold z
    split <;> split
    · exact Commute.refl _
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.refl _
  have hl : LeftCover z :=
    ⟨fun i => if i = 0 then 0 else 1, by simp [Fin.sum_univ_two,z]⟩
  simpa [Fin.sum_univ_two,z] using d.diffuse_unit h hd z hm hc hl

variable {G : Ground} {A : Arena G} {s : Scores A d.R} [s.Play d]

lemma strict_inv_shift (h : d.Diffuse J x) (hd : Disjoint J I)
    (hy : y ∈ d.onWord I) (hx : s.Clear x) (hs : s.Strict y) :
    ∃ z, (y+x)*z = 1 ∧ z*(y+x) = 1 ∧ s.Strict z := by
  have hu := h.isUnit_shift hd hy
  have hstrict := hs.add hx.strict
  refine ⟨↑hu.unit⁻¹, hu.unit.mul_inv, hu.unit.inv_mul, (s.unit hu.unit).rat hstrict.rat,
    fun p => ((s.strictAt_inv_iff (x := hu.unit) (hstrict.strictAt p)).mpr ?_).ok⟩
  change IsUnit (s.tan p (y+x))
  rw [s.tan_add (hs.strictAt p) (hx.strictAt p), s.tan_clear p hx]
  exact h.isUnit_shift hd (s.tan_word (hs.strictAt p) hy)

end Shadow.Model.Diffuse

namespace Game.Spark

variable {G : Ground} {A : Arena G} {c : Context G.Z}
  {g : Game G k} {s : Scores A g.R} [s.Play g.model] [g.model.Pencils]
  {j : g.pool.I} {x : g.Chart c}

lemma isUnit (hx : g.Spark s j x) (h : g.OperatorRules s) : IsUnit x := by
  apply h.unit_eye
  intro p y
  simpa using (hx.diffuse_eye h p y).isUnit_shift (I := ∅)
    (by simp) (zero_mem (g.model.onWord ∅))

/-- Shift and its inverse both in the background. Parameter I' lets
users pick their own union word. -/
lemma bg_add (hx : g.Spark s j x) (h : g.OperatorRules s)
    {I I'} (hI : I ≤ I') (hj : j ∈ I') (hd : j ∉ I)
    {y} (hy : y ∈ (g.stage c).bg I) :
    let f := y + (g.stage c).values x
    f ∈ (g.stage c).bg I' ∧ ∃ z ∈ (g.stage c).bg I', f*z = 1 ∧ z*f = 1 := by
  intro f
  have hf : f ∈ (g.stage c).bg I' := add_mem ((g.stage c).mono hI hy)
    ((g.stage c).mono (Finset.singleton_subset_iff.mpr hj) (Stage.Obs.bg hx.word))
  choose z h₁ h₂ hz using fun p =>
    (hx.diffuse p).strict_inv_shift (Finset.disjoint_singleton_left.mpr hd)
      ((g.stage c).valid hy p) (hx.clear p) ((h.covariant hy).strict p)
  have h₁' : f * z = 1 := funext h₁
  have h₂' : z * f = 1 := funext h₂
  exact ⟨hf, z, h.inverse hf h₁' h₂' hz, h₁', h₂'⟩

end Game.Spark

end OAI.NumberTheory.Langlands.FundamentalCurve

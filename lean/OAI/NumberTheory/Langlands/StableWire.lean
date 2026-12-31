module

public import OAI.NumberTheory.Langlands.TransverseStable
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Stable splitting from transverse projections
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u
variable {A K : Ac.{u}} [Tensor A] [Tensor K] [Abel K] [Measured K] [TensorMeasured K]

private theorem TFun.compresses_of_wire {j : TFun A K} {r : A → ℝ}
    (hm : ∀ X, len K (j X) = r X)
    [j.wireSys.HasTransverse] :
    j.Compresses r := by
  have he (X) : j.wireSys.mass X = r X :=
    ((len K).sb_top _).trans (hm X)
  refine ⟨hm, ?_, ?_⟩
  · intro x hx
    obtain ⟨X, h⟩ := j.wireSys.exists_mass x hx
    exact ⟨X, (he X).symm.trans h⟩
  · intro U X i Y hi hy
    obtain ⟨W, f, hw, hf⟩ := j.wireSys.transverse X Y
    rw [he] at hw
    have hp := hf i.range
    rw [he] at hp
    change (len K).sb ((j.map f).push
      ((j.mul X W).hom.push ((tRight (j W)).sub i.range))) =
      min ((len K).rk i) (r Y) at hp
    rw [(len K).rk_monic hi, hy, min_self, (tRight_exact _).sub_range, ← Mor.range_seq,
      ← Mor.range_seq] at hp
    refine ⟨W, hw, (j.mul X W).hom ≫ₐ j.map f ≫ₐ (j.mul Y W).inv, ?_⟩
    rw [(len_faithful K).isIso_iff, ← Mor.seq_assoc, ← Mor.seq_assoc,
      (len K).rk_seq_monic _ (j.mul _ _).inv_monic, len_tObj, len_tObj, hm, hm, hy,
      hw, mul_one]
    exact ⟨hp, hp⟩

public theorem UniversalTransverse.compresses {j : TFun A K} {r : A → ℝ}
    (h : UniversalTransverse r) (hm : ∀ X, len K (j X) = r X) :
    j.Compresses r := by
  have := h.hasTransverse j.wireSys (funext fun X =>
    ((len K).sb_top _).trans (hm X))
  exact j.compresses_of_wire hm

end OAI.NumberTheory.Langlands


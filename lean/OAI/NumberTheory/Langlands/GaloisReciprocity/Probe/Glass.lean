module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spot
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.ComplexOps
import OAI.NumberTheory.Langlands.MapPurity
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Glaze from weight-monodromy

At every spot away from the coefficient prime, traces pass to WD. For weight-zero
objects, inversion character identity follows WD purity. Moreover at all embeddings,
so the algebraic traces are CM-contained.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open scoped ComplexConjugate
open WeightMonodromy

variable [PeriodRings] [LocalWDData] [GlobalWeightMonodromy] [GeoWeightPurity]
    {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {X : FRep (QpBar ℓ) (AbsGal F)}

lemma Cool.pureAt (h : Cool ι X) (v : FinPlace F) :
    PureAt X v 0 := by
  apply (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h.geom v).common
  intro Y hY hm
  rw [(h.geom.hasWeight_iff _ _).mp h.wt _ hY hm]
  norm_num

omit [PeriodRings] [GlobalWeightMonodromy] [GeoWeightPurity] in
private lemma pure_char_inv {v : FinPlace F} (hp : PureAt X v 0)
    (σ : QpBar ℓ →+* ℂ) (w : LocalWeil v.Comp) :
    σ ((X.wd v).r.char w⁻¹) = conj (σ ((X.wd v).r.char w)) := by
  rw [← FRep.char_map, ← FRep.char_map]
  exact (hp.pure.map σ).cpure.char_inv w

lemma Cool.char_cm (h : Cool ι X) (v : FinPlace F) (w : LocalWeil v.Comp) :
    (X.wd v).r.char w ∈ maximalCM _ := by
  refine mem_maximalCM.mpr ⟨?_, _, fun σ => pure_char_inv (h.pureAt v) σ w⟩
  rw [← FRep.sum_roots]
  rw [← mem_algebraicClosure_iff]
  apply multiset_sum_mem
  intro x hx
  obtain ⟨_,e⟩ := (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h.geom v).weights w x hx
  exact mem_algebraicClosure_iff.mpr e.1

theorem glass [LocalWDTheory] : Glass where
  glass {F} _ _ {ℓ} _ {ι X} h {v} hp := by
    have eq (w : LocalWeil v.Comp) :
        gRead ι X v w = ι ((X.wd v).r.char w) / X.dim := by
      have hchar := (h.geom.loc v).localWD_char (by rwa [v.resChar_comp])
      rw [FRep.wd, hchar]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro w
      filter_upwards [(X.wd v).openKer.eventually_eq w] with x hx
      rw [eq, eq, FRep.char, FRep.char, hx]
    · intro w
      rw [eq]
      exact div_mem (map_mem_maximalCM ι.toRingHom (h.char_cm v w)) (natCast_mem _ _)
    · intro w
      rw [eq, eq, map_div₀, map_natCast]
      exact congrArg (· / _) (pure_char_inv (h.pureAt v) ι.toRingHom w)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

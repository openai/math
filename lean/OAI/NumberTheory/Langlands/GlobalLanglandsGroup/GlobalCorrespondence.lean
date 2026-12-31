module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalBijection
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RecMatch.Match
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.LocalLaws
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.MackeyWeil
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
import OAI.NumberTheory.Langlands.ParamBasic

/-!
# Global correspondence (`intro:main`)

We express this as a bijection from UCusp to classes that are simple of the
right dimension (`GlobalBijection`, also the target of `inv:main`), plus
compatibility with LLC at all prolongations. We include the local group
identification in the formulation; the ramification and matching parts
include those of `loc:main`.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField _root_.Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [Stabilizers K] [FullLocal K]

section
variable [FullLocalBasic K] [GenuineWeil K]

structure GlobalPlaces : Prop where
  finite (v : FinPlace F) (P : Prolong K ι v) :
    IsClosedEmbedding P.genuineLocFin ∧ Set.range P.genuineLocFin = P.D
  infinite (v : InfinitePlace F) (P : Prolong K ι v) :
    IsClosedEmbedding P.locInf ∧ Set.range P.locInf = P.D
  ramification (v : FinPlace F) (P : Prolong K ι v) (r : ℝ) :
    (UpperRam.ram r).map ((LocalWeil.toGalois _).comp P.proj).toMonoidHom =
      AbsGal.upper v.Comp r
  ramification_embedding (v : FinPlace F) (P : Prolong K ι v) (r : ℝ) :
    IsClosedEmbedding (fun x : UpperRam.ram (W := P.W) r =>
      LocalWeil.toGalois _ (P.proj x))
  exists_prolong (v : Place F) : Nonempty (Prolong K ι v)
  prolong_point (v : Place F) (x : PlacePt K) (hx : x.place ι = v) :
    ∃ P : Prolong K ι v, P.pt = x
  conjugate_finite (v : FinPlace F) (P Q : Prolong K ι v) :
    ∃ z, ∀ x, Q.genuineLocFin x = z * P.genuineLocFin x * z⁻¹
  conjugate_infinite (v : InfinitePlace F) (P Q : Prolong K ι v) :
    ∃ z, ∀ x, Q.locInf x = z * P.locInf x * z⁻¹

structure GlobalCorrespondence [HasCoeff K] (n : ℕ) : Prop where
  bijection : GlobalBijection K ι n
  places : GlobalPlaces K ι
  finite (π : UCusp F n) (v : FinPlace F) (P : Prolong K ι v) :
    localRec (π.loc v).toIrr = (xRep K ι π).dual.toParam.comp P.genuineLocFin
  infinite (π : UCusp F n) (v : InfinitePlace F) (P : Prolong K ι v) :
    (π.loc (.infinite v)).archParam = (xRep K ι π).dual.toParam.comp P.locInf

end

variable [FullLocalLaws K] [GenuineLocal K]

theorem globalPlaces : GlobalPlaces K ι where
  finite _ P := ⟨P.genuineLocFin_isClosedEmbedding, P.range_genuineLocFin⟩
  infinite _ P := ⟨P.locInf_isClosedEmbedding, P.range_locInf⟩
  ramification _ P := FullLocalRam.proj P
  ramification_embedding v P r := by
    have : CompactSpace (UpperRam.ram (W := P.W) r) :=
      isCompact_iff_compactSpace.mp (UpperRam.compact_ram _ _)
    refine Continuous.isClosedEmbedding ?_ ?_
    · fun_prop
    · exact (LocalWeil.injective_toGalois _).comp
        (P.proj_injective.comp Subtype.val_injective)
  exists_prolong v := ⟨Prolong.std K ι v⟩
  prolong_point := Prolong.exists_pt ι
  conjugate_finite v P Q := by
    obtain ⟨b,hf,hg⟩ := LocalArc.exists_base Q P (.id F) (.id _) continuous_id (fun _ => rfl)
    obtain ⟨r,h⟩ := (MotionArc.id K ι).restrict_genuineLocFin Q P b hf
    refine ⟨r,fun x => ?_⟩
    have hloc : b.weilFin x = x := by
      change ((LocalWeil.map b.g _ x.1), x.2) = x
      simp [hg, LocalWeil.map_id_apply]
    rw [← div_eq_mul_inv, eq_div_iff_mul_eq']
    simpa [hloc] using h x
  conjugate_infinite v P Q := by
    obtain ⟨b,hf,hg⟩ := LocalArc.exists_base Q P (.id F) (.id _) continuous_id (fun _ => rfl)
    obtain ⟨r,h⟩ := (MotionArc.id K ι).restrict_locInf Q P b hf
    refine ⟨r,fun x => ?_⟩
    rw [← div_eq_mul_inv, eq_div_iff_mul_eq']
    simpa [hg, LocalWeil.map_id_apply] using h x

theorem globalCorrespondence [HasCoeff K] [Pu K] [Corr K] [RecMatch K]
    (n : ℕ) [NeZero n] : GlobalCorrespondence K ι n where
  bijection := (Corr.upTo ι).bijection le_top
  places := globalPlaces K ι
  finite π v P := by
    rw [xRep, URep.Class.dual_dual]
    refine (RecMatch.loc (K := K) ι π v).symm.trans ?_
    let Q := Prolong.std K ι v
    change (coeff K ι π).toParam.comp Q.genuineLocFin = _
    obtain ⟨z,h⟩ := (globalPlaces K ι).conjugate_finite v P Q
    ext x
    rw [Param.char_comp, Param.char_comp, h, Param.char_conj]
  infinite π v P := by
    rw [xRep, URep.Class.dual_dual]
    exact ((Pu.ok ι).arch le_top π v P).symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

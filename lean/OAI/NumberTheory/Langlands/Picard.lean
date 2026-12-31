module

public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.GroupTheory.Langlands.WeilTransfer
public import OAI.NumberTheory.Langlands.TraceNorm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.ClassicalKernel
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# The idelic quotients of the motion groups

P2 §19 (`fc:picard:theorem` and the punctured equality of `fc:picard:wave`),
interfaces on the Picard (abelian) side. Uses **arithmetic** convention.
For minimal data and time properties see
`OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands

open GlobalLanglandsGroup FundamentalCurve Set

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
  {F : Type} [Field F] [NumberField F]

/-- Functoriality of the idelic maps. "Section" of time in a topological
group means a continuous *homomorphic* section. -/
class PicardLaws : Prop extends Picard K where
  central {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (s : Multiplicative ℝ →ₜ* TimeGroup K)
    (hc : ∀ t, s t ∈ Subgroup.center (TimeGroup K))
    (ht : ∀ t, (s t).1 = t) (t : Multiplicative ℝ) :
    ∃ z : ZF K ι, ZF.subtype K ι z = s t ∧ picard K ι z = IdeleClass.sectionTime F t
  norm {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι') (z : ZF K ι') :
    IdeleClass.norm a.f.base (picard K ι' z) = picard K ι (a.map z)
  transfer {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι') (z : ZF K ι) :
    ver a.map.toMonoidHom (picard K ι').toMonoidHom z =
      IdeleClass.map a.f.base (picard K ι z)

/-- Identify the punctured wave on idèle classes. -/
class PicardWave [MeasurableSpace K] [Wave K] : Prop where
  kernel {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    mapOffOne (picard K ι) (Wave.omegaSub (KF K ι)) = classicalKernel F

variable [Stabilizers K]

/-- Identify images of each finite stabilizer and its slices. -/
class PicardFinite : Prop where
  image_slice {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (v : FinPlace F) (x : PlacePt K) (h : x.place ι = v) (t : ℝ) :
    picard K ι '' {z : ZF K ι | z ∈ x.DF ι ∧ z.1.toAdd = t} =
      IdeleClass.single v '' {a : v.Compˣ | ordInt a.val * Real.log v.q = t}

namespace PicardFinite

variable {K} [PicardFinite K] {ι : ClosureHom ℚ F}

theorem exists_single (v : FinPlace F) (x : PlacePt K) (h : x.place ι = v)
    {z : ZF K ι} (hz : z ∈ x.DF ι) :
    ∃ a : v.Compˣ, ordInt a.val * Real.log v.q = z.1.toAdd ∧
      IdeleClass.single v a = picard K ι z := by
  change picard K ι z ∈ IdeleClass.single v ''
    {a : v.Compˣ | ordInt a.val * Real.log v.q = z.1.toAdd}
  rw [← image_slice ι v x h]
  exact ⟨z, ⟨hz, rfl⟩, rfl⟩

theorem image_DF (v : FinPlace F) (x : PlacePt K) (h : x.place ι = v) :
    picard K ι '' (x.DF ι : Set _) = range (IdeleClass.single v) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, _, ha⟩ := exists_single v x h hz
    exact ⟨a, ha⟩
  · rintro _ ⟨a, rfl⟩
    apply image_mono (s := {z : ZF K ι | z ∈ x.DF ι ∧
      z.1.toAdd = ordInt a.val * Real.log v.q}) (fun z hz => hz.1)
    rw [image_slice ι v x h]
    exact ⟨a, rfl, rfl⟩

variable (K ι)

theorem image_placeSlice (v : FinPlace F) (t : ℝ) :
    picard K ι '' placeSlice K ι v t =
      IdeleClass.single v '' {a : v.Compˣ | ordInt a.val * Real.log v.q = t} := by
  apply Subset.antisymm
  · rintro _ ⟨z, ⟨rfl, x, hx, hz⟩, rfl⟩
    exact exists_single v x hx hz
  · obtain ⟨x, hx⟩ := PlacePt.place_surjective K ι v
    rw [← image_slice ι v x hx]
    exact image_mono (fun z hz => ⟨hz.2, x, hx, hz.1⟩)

theorem image_placeSlice_int (v : FinPlace F) (n : ℤ) :
    picard K ι '' placeSlice K ι v (n * Real.log v.q) =
      IdeleClass.single v '' {a : v.Compˣ | ordInt a.val = n} := by
  have hq : 0 < Real.log v.q := Real.log_pos (by exact_mod_cast v.one_lt_q)
  simp only [image_placeSlice, mul_left_inj' hq.ne', Int.cast_inj]

theorem image_frobs (v : FinPlace F) :
    picard K ι '' frobs K ι v =
      IdeleClass.single v '' {a : v.Compˣ | ordInt a.val = 1} := by
  simpa [frobs] using image_placeSlice_int K ι v 1

end PicardFinite

end OAI.NumberTheory.Langlands

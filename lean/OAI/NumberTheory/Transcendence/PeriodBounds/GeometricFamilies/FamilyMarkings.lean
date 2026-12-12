module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
import all OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison

-- Need hidden theorem types for reuse in Golf.

/-!
# Tagging

Adapts V.Calibration.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Groups OAI.NumberTheory.Transcendence.IteratedPeriods Cell OAI.NumberTheory.Transcendence.MumfordTate Geo

namespace FiberMarkings

variable {S : Scheme.{0}} {X : Cell (SFT S)} {s : S.pt ℂ} {i : ℤ}
  {n : Type} [Fintype n] (b : Basis n ℚ (X.HB s ℚ i))

lemma along {T : Scheme.{0}} {Y : Cell (SFT T)} {t : T.pt ℂ} {u : T ⟶ S}
    {f : Along Y X u} (e : u.pt t = s) (b' : Basis n ℚ (Y.HB t ℚ i))
    (hb : ∀ j, b' j = f.pullB ℚ i e (b j)) :
    (f.pullB ℂ i e).comp (readout b) = readout b' := by
  classical
  apply LinearMap.ext
  intro v
  simpa using (readout_pull ((Expresses.one b').congr_left hb) v).symm

variable [Mixed] {k : Type} [Field k] {y : k →+* ℂ} {u : Sp k ⟶ S}
  {Y : Cell (SchFT k)} {f : Along Y X u}

lemma flags (c : f.IsCart) (e : u.pt (Sp.pt y) = s) :
    (∀ w, (Y.W y ℂ i w).comap ((f.pullB ℂ i e).comp (readout b)) =
      (CohomologyFiber.W X s i w).comap (readout b)) ∧
    (∀ p, (Y.F y i p).comap ((f.pullB ℂ i e).comp (readout b)) =
      (CohomologyFiber.F X s i p).comap (readout b)) :=
  ⟨fun w => Submodule.ext fun v => (CohomologyFiber.field c e i w (readout b v)).1,
   fun p => Submodule.ext fun v => (CohomologyFiber.field c e i p (readout b v)).2⟩

public lemma tags_field [DecidableEq n] (M : MHS n)
    (c : f.IsCart) (e : u.pt (Sp.pt y) = s) :
    Tags s b M ↔
      (∀ w, M.W w = (Y.W y ℂ i w).comap ((f.pullB ℂ i e).comp (readout b))) ∧
      (∀ p, M.F p = (Y.F y i p).comap ((f.pullB ℂ i e).comp (readout b))) := by
  simp only [flags b c e]
  exact ⟨fun h => ⟨h.W,h.F⟩, fun h => ⟨h.1,h.2⟩⟩

lemma tagged [ArchTheory] [DecidableEq n] : ∃ M, Tags s b M := by
  let r := Frames.ofB (b.map (CohomologyFiber.bch X s i ℚ))
  refine ⟨r.mhs, (tags_field b _ (X.isCart_bc _) (CohomologyFiber.idpt_pt s)).mpr ?_⟩
  rw [along b _ r.b (b.map_apply (CohomologyFiber.bch X s i ℚ))]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

end FiberMarkings

open FiberMarkings in
public theorem Tagging.of_prerequisites [Mixed] [ArchTheory] : Tagging where
  tags b := tagged b
  fits_iff {A _ X n _ _ s i b M} := by
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := Sp.ptEquiv.symm.surjective s
      let e := hol_pt_comp (RingHom.id_comp a)
      exact (tags_field b M (X.isCart_bc _) e).mpr (h _ _ e (X.isCart_bc _))
    · intro h k _ r t Y f e c
      exact (tags_field b M c e).mp h
  pull {S T X Y s t u} f h i p := by
    obtain ⟨a,d⟩ := CohomologyFiber.strict f.hom t i p
    constructor <;> intro v hv <;> rw [Submodule.mem_comap, Along.pullB_fac]
    · exact (a.le ⟨_, (CohomologyFiber.along (X.isCart_bc _) h i p v).1.mpr hv, rfl⟩).2
    · exact (d.le ⟨_, (CohomologyFiber.along (X.isCart_bc _) h i p v).2.mpr hv, rfl⟩).2

namespace FiberMarkings

/-! Replacements for Golf -/

lemma along_betti : type_of% @betti_along := by
  intro A B _ _ X Y i n _ x y b b' σ u e hb v
  exact LinearMap.congr_fun (along b e b' (fun j => (hb j).symm)) v

lemma flag_read : type_of% @CohomologyFamily.fiberFrames_filtrations := by
  intro ι B n X x _ k _ s φ Y f h b r hr _ c
  have z := flags b c (CohomologyFamily.pt_eq h)
  rw [along b _ r.b hr] at z
  exact ⟨funext z.1, funext z.2⟩

lemma family_mark {ι : Type} {B : RationalPrincipalOpen ι} {n : Type}
    (X : CohomologyFamily B) {x : B.domain} [Fintype n] (h : Mixed) (a : ArchTheory)
    [DecidableEq n] (b : X.Mark n x) :
    Function.Bijective (X.vec b) ∧ ∃ M : MHS n, M.W = X.W b ∧ M.F = X.F b := by
  have := h
  have := a
  obtain ⟨M,h⟩ := tagged b
  exact ⟨readout_bijective b,M,funext h.W,funext h.F⟩

end FiberMarkings

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

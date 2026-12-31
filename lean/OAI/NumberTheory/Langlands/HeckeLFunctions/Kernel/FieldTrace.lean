module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Represent
public import OAI.NumberTheory.Langlands.Harmonic.ProfileAction
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.PlaceDegree

/-!
# Coefficient graph and trace formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K]

section

variable (H : Harmonic K) {B : OpenSubgroup K}
  (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

/-- Properties of a class representing the graph: kernel
action exactly the integrated pullback; supertrace via diagonal. -/
structure GraphAction (h : ℝ → ℂ) (w : H.RE (EndC E) 2) : Prop where
  valid : (H.fieldChart E B.index).Valid w
  acts (d) : (H.fieldChart E B.index).op w d = (H.flow d B E).integrate h
  nuclear (d) : Schatten.IsTraceClass ((H.flow d B E).integrate h)
  formula : H.supertrace B E h = reading B.index (H.pullRE dd (.id ℂ _) w)

omit [LocalReg K] in
lemma action [Nontrivial H] {h : C_c(ℝ, ℂ)} (r : RangeD h) (w : H.RE (EndC E) 2)
    (hr : Represents E (r.rolls B) (0 : Fin 2) 1 (r.graph E) w) : GraphAction H E h w := by
  have hw := (H.kernelE_graph_iff (deg K) r.open_perms _ (r.sliced_support E) _).mp hr.kernel
  have hs := hr.class_fixed
  have ht := hw.trace_formula ((H.mem_invarPiece ..).mp hs).2
  exact ⟨(H.field_valid ..).mpr hs, hw.operator, ht.1, ht.2.trans (diag_reading ..)⟩

omit [LocalReg K] in
lemma hit [Nontrivial H] [(land K).DivPull]
    (g : Geometry H) {h : C_c(ℝ, ℂ)} (r : RangeD h)
    (ht : Schatten.IsTraceClass ((H.flow 1 B E).integrate h)) :
    ∃ w : H.RE (EndC E) 2, Represents E (r.rolls B) (0 : Fin 2) 1 (r.graph E) w := by
  obtain ⟨w,hw⟩ := Harmonic.kernel_of_grade_one g.mixed ht
  exact ⟨w,r.represents E g hw⟩

variable (h : TimeTest)

/-- Coefficient graph class in harmonic coordinates, on any permission
given by an open set of times containing test support.
Diagonal pull of the class represents regularization; if transverse this
regularization is ordinary pull, see `RangeD.transverse`.
-/
structure FieldTrace (w : H.RE (EndC E) 2) : Prop extends GraphAction H E h w where
  square (r : RangeD h) :
    Represents E (r.rolls B) (0 : Fin 2) (1 : Fin 2) (r.graph E) w
  diagonal :
    Represents E (curve_rolls B) (0 : Fin 1) (0 : Fin 1)
      (diagD E h) (H.pullRE dd (.id ℂ _) w)
  local_term : reading B.index (H.pullRE dd (.id ℂ _) w) =
    B.index * deg K (localContribution E h)


theorem field_trace [Nontrivial H] [(land K).DivPull]
    (g : Geometry H) (c : Calibration H) :
    ∃ w, FieldTrace H E h w := by
  obtain ⟨w,hw⟩ := reg_existsE g.mixed c (profile_cyl E h)
  have rep (r : RangeD h) := r.represents E g hw
  exact ⟨w, {
    square := rep
    diagonal := diag_represents E g c hw
    toGraphAction := action H E _ _ (rep (RangeD.all _))
    local_term := reading_profile E h c hw
  }⟩

end

namespace FieldTrace

open FundamentalCurve

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {H : Harmonic K}
  {E : HilbRep (ZF K ι)} [FiniteDimensional ℂ E] {h : TimeTest}
  {w : H.RE (EndC E) 2} (t : FieldTrace H E h w)

include t

/-- Fine decomposition by the contributions to regularized intersection. -/
theorem places :
    HasSum (contribution E h) (H.supertrace (KF K ι) E h) := by
  rw [t.formula, t.local_term]
  exact contribution_sum ..

/-- Special case with support avoiding time zero (or just vanishing there). -/
theorem stabilizer_trace (h0 : h 0 = 0)
    (x : Place F → PlacePt K) (hx : ∀ v, (x v).place ι = v) :
    HasSum (fun v => ∫ z,
      HilbRep.pulse h z.1.toAdd * E.flowRep.dual.char z ∂(x v).fieldContact ι)
      (H.supertrace (KF K ι) E h) :=
  (funext (fun v => (contribution_field E h h0 v _ (hx v)).2)) ▸ t.places

theorem expansion [FullLocal K] [PlaceLaw K] (hu : E.Unitary) :
    H.supertrace (KF K ι) E h = (E.parameter hu).euler.trace h := by
  have hp := PlaceLaw.formula (E.parameter hu) h h.smooth h.compact
  choose x hx using PlacePt.place_surjective K ι
  have e := hp.sum x hx
  rw [← funext (fun v => contribution_placeTerm E h hu v (x v) (hx v))] at e
  exact t.places.unique e

end FieldTrace

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

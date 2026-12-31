module

public import OAI.NumberTheory.Langlands.Harmonic.KernelUnary
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Trace
import OAI.NumberTheory.Langlands.KernelDuality

/-!
# Field chart

Paper 3 §§9,26 in model coordinates. `n` is the integration factor,
the degree of the field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions.Kernel PTensor
open scoped HilbRep

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {B : OpenSubgroup K} [BaireSpace (TimeGroup B)]
  (H : Harmonic K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] (n : ℂ)

/-- Geometric operations on classes with coefficients (upstairs models).
Legs are the *field* flow spaces. -/
abbrev fieldChart : Chart (H.RE E 1) (H.RE E.dual 1) (H.RE (EndC E) 2) where
  r := H.flowLegs E
  s := H.flowLegs E.dual
  box := H.boxE E
  pair := H.pairE E n
  diag := H.diagE E n
  act := H.actE E n
  cube := H.cubeE E n

lemma field_cross (y x) : (H.fieldChart E n).cross y x = H.crossE E y x :=
  H.boxE_tmul E y x

lemma field_compatible [CompactSpace K] (hn : n ≠ 0) :
    (H.fieldChart E n).Compatible where
  right := H.flowLegs_split E
  left := H.flowLegs_split E.dual
  perfect := fun d =>
    H.bijective_of_pd d B E hn _ (fun y x => H.pairE_flowIn E n d x y)
  unmatched h x y :=
    H.pairE_unmatched E n h (H.homog_flowIn E _ x) (H.homog_flowIn E.dual _ y)
  diagonal d y x := by
    rw [field_cross]
    exact H.diagE_cross E n d (H.homog_flowIn E.dual _ y) (H.homog_flowIn E _ x)
  action y x a := by rw [field_cross]; exact H.actE_cross E n y x a
  composition y x y' x' := by
    rw [field_cross, field_cross, field_cross]
    exact H.cubeE_cross E n y x y' x'

/-- Geometric diagonal, kernel trace theorem and cube rule (field model). -/
theorem field_diagonal [CompactSpace K] (hn : n ≠ 0) : (H.fieldChart E n).Diagonal :=
  (H.field_compatible E n hn).diagonalLaw

omit [IsTopologicalGroup K] [BaireSpace (TimeGroup B)] [FiniteDimensional ℂ E] in
private lemma turnE_pr (r : Fin 2 → B) (i : Fin 2) (x) :
    H.pullRE (roll B r) (atLeg E i r) (H.pullRE (pr i) (.id _ _) x) =
      H.pullRE (pr i) (.id _ _) (H.turnE E (fun _ => r i) x) := by
  rw [turnE, ← ContinuousLinearMap.comp_apply, ← pullRE_comp]
  conv_rhs => rw [← ContinuousLinearMap.comp_apply, ← pullRE_comp]
  unfold pr
  rw [roll_relabel]
  rfl


abbrev turnBoth (r : Fin 2 → B) :
    H.RE (EndC E) 2 →L[ℂ] H.RE (EndC E) 2 :=
  H.pullRE (roll B r) (atEnds E 0 1 r)

omit [FiniteDimensional ℂ E] in
lemma turnBoth_crossE (r : Fin 2 → B) (y x) :
    H.turnBoth E r (H.crossE E y x) =
      H.crossE E (H.turnE E.dual (fun _ => r 0) y) (H.turnE E (fun _ => r 1) x) := by
  change H.turnBoth E r _ =
    ((H.R 2).prodTwist (outer E)
      (H.pullRE (pr (0:Fin 2)) _ (H.turnE E.dual _ y))
      (H.pullRE (pr (1:Fin 2)) _ (H.turnE E _ x)))
  rw [← H.turnE_pr E.dual r, ← H.turnE_pr E r]
  exact (H.R 2).prodTwist_natural (outer E) (outer E) (H.pullR _)
    (atLeg E.dual 0 r) (atLeg E 1 r) _ (outer_natural E 0 1 r) _ _


private lemma valid_sq {U V W B : Type} [One B]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (C : Chart U V W) {g : CGrade U} {h : CGrade V} {q : CGrade W}
    {r : Legs U} {s : Legs V} (hr : r.Presents g) (hs : s.Presents h)
    (hf : ∀ i j y x, h.Homog i y → g.Homog j x → q.Homog (i+j) (C.cross y x))
    {u : (Fin 1 → B) → U →L[ℂ] U} {v : (Fin 1 → B) → V →L[ℂ] V}
    (hu : u 1 = .id ℂ U) (hv : v 1 = .id ℂ V)
    (hru : C.r.Restricts r u) (hsv : C.s.Restricts s v)
    {t : (Fin 2 → B) → W →L[ℂ] W}
    (ht : ∀ a y x, t a (C.cross y x) = C.cross (v (fun _ => a 0) y) (u (fun _ => a 1) x))
    (w : W) : C.Valid w ↔ q.Homog 2 w ∧ ∀ a, t a w = w := by
  let p (a b : Fin 1 → B) : Fin 2 → B := ![a 0, b 0]
  have hp (a b y x) : t (p a b) (C.cross y x) = C.cross (v a y) (u b x) := by
    rw [ht]
    have h1 : (fun _ => p a b 0) = a := funext fun i => congrArg a (Subsingleton.elim ..)
    have h2 : (fun _ => p a b 1) = b := funext fun i => congrArg b (Subsingleton.elim ..)
    rw [h1,h2]

  rw [C.valid_iff_invariant _ _ _ (C.proj_two hr hs hf) hu hv hru hsv
    (fun a b => t (p a b)) hp]
  refine and_congr ⟨fun e => e ▸ q.homog_proj 2 w, fun hw => hw.proj_self⟩
    ⟨fun h a => ?_, fun h a b => h (p a b)⟩
  have ea : a = p (fun _ => a 0) (fun _ => a 1) := by
    funext i
    fin_cases i <;> rfl
  rw [ea]
  exact h (fun _ => a 0) (fun _ => a 1)

/-- Square kernels in the field chart are precisely degree-2 classes in
model coordinates for the field-curve square with external coefficients. -/
theorem field_valid (w) :
    (H.fieldChart E n).Valid w ↔
      w ∈ H.invarPiece (roll B) (atEnds E (0:Fin 2) 1) 2 := by
  rw [mem_invarPiece, mem_invar]
  refine valid_sq (H.fieldChart E n) (H.presents_legsE E) (H.presents_legsE E.dual) ?_
    (H.turnE_one E) (H.turnE_one E.dual)
    (H.flowLegs_restricts E) (H.flowLegs_restricts E.dual) (t := H.turnBoth E) ?_ w
  · intro _ _ _ _ hy hx
    rw [field_cross]
    exact H.crossE_homog E hy hx
  · intro a y x
    rw [field_cross, field_cross]
    exact H.turnBoth_crossE E a y x

end OAI.NumberTheory.Langlands.Harmonic

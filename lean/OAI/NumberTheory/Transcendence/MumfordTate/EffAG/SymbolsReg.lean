module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsPt

/-! # Symbolic points: regular functions, opens, closed subschemes

Computations with regular functions amount to evaluation at symbolic points.
This also allows us to deal with `fullMapData`, by acting on points.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame PP

/-! ## Opens -/

private theorem atPoint_iff {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {X : SchFT R} [AGFrame X] (p : X.X.pt A → Prop) (x : X.X.pt A) :
    (∃ a, names a x ∧ ∃ y, X.π.pt y = X.π.pt x ∧ names a y ∧ p y) ↔ p x := by
  obtain ⟨a,h⟩ := exists_name x
  exact ⟨fun ⟨_,hx,_,e,hy,hp⟩ => AGFrame.unique e hy hx ▸ hp,
    fun hp => ⟨a,h,x,rfl,h,hp⟩⟩

@[scoped effect] lemma openEpp :
    Can (RR R, SCH R X, INPUT U : X.X.Opens, epp (onOpen X U)) := by
  eff_intro' R X (U,h)
  eff_apply h

@[scoped effect] lemma inOpenP :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      INPUT U : X.X.Opens, ALL x, kPt G X x ⟶ₑ kP G (x.support ∈ U)) := by
  eff_intro' D A δ G R X U x
  eff_kvia ∃ a, names a x ∧ applied (onOpen X U) (X.π.pt x).toRingHom a
  · eff
  · simp only [applied,onOpen,Sp.pt_toRingHom]
    exact atPoint_iff (fun y => y.support ∈ U) x

/-- Introduction rules use one symbolic point of X, with symbolic
computation over the base R of X. -/
scoped macro "SYMBOLICPT " R:term:max ppSpace X:term:max ppSpace
    A:ident r:ident G:ident x:ident h:ident ", " t:term : term =>
  `(LOCALMODEL $R $A $r $G,
    ALL ($x:ident : Scheme.pt (SFT.X $X) $A)
        ($h:ident : Scheme.Hom.pt (SFT.π $X) $x = Sp.pt $r),
      kPt $G $X $x ⟶ₑ $t)

lemma introOpen :
    Can (ER R, ESCH R X, ALL U : X.X.Opens,
      (SYMBOLICPT R X A ρ G x _h, kP G (x.support ∈ U)) ⟶ₑ getE U) := by
  eff_intro' R X U
  eff_symbolic
  unfold onOpen
  eff

@[scoped effect] lemma openTop :
    Can (ER R, ESCH R X, getE (⊤ : X.X.Opens)) := by
  eff_intro' R X
  eff_apply introOpen
  · eff
  · eff
  · simp
    eff

/-! ## Closed -/

@[scoped effect] lemma closedEpp :
    Can (RR R, SCH R X, INPUT I : X.X.IdealSheafData, epp (onClosed X I)) := by
  eff_intro' R X (I,h)
  eff_apply h

@[scoped effect] lemma inClosedP :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      INPUT I : X.X.IdealSheafData, ALL x, kPt G X x ⟶ₑ
        kP G (x ∈ Set.range I.subschemeι.pt)) := by
  eff_intro' D A δ G R X I x
  eff_kvia ∃ a, names a x ∧ applied (onClosed X I) (X.π.pt x).toRingHom a
  · eff
  · simp only [applied,onClosed,Sp.pt_toRingHom]
    exact atPoint_iff _ x

lemma introClosed :
    Can (ER R, ESCH R X, ALL I : X.X.IdealSheafData,
      (SYMBOLICPT R X A ρ G x _h, kP G (x ∈ Set.range I.subschemeι.pt)) ⟶ₑ getE I) := by
  eff_intro' R X I
  eff_symbolic
  unfold onClosed
  eff

/-! ## Regular functions -/

lemma introReg :
    Can (ER R, ESCH R X, INPUT U : X.X.Opens, ALL f : X.X.Raw,
      (SYMBOLICPT R X A ρ G x _h, ALL _ : x.support ∈ U, kT G (x.eval f)) ⟶ₑ
      regData X U f) := by
  eff_intro' R X U f
  eff_symbolic
  unfold regGraph
  eff

-- Can often fire via local hypothesis for open membership.
@[scoped effect 500] lemma evalT :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      ALL (U : X.X.Opens) (f : X.X.Raw), regData X U f ⟶ₑ
        ALL x, kPt G X x ⟶ₑ ALL _ : x.support ∈ U, kT G (x.eval f)) := by
  eff_intro' D A δ G R X U f x hx
  eff_apply graphT
  eff_intro z _
  eff_kvia ∃ a, names a x ∧
    applied (regGraph X U f) (X.π.pt x).toRingHom (Sum.elim a (fun _ => z))
  · eff
  · simp only [applied,regGraph,Sp.pt_toRingHom,Sum.elim_comp_inl,Sum.elim_inr]
    exact (atPoint_iff (fun y => y.support ∈ U ∧ y.eval f = z) x).trans
      (and_iff_right hx)

@[scoped effect 300] lemma evalTopT :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      ALL f, regData X ⊤ f ⟶ₑ ALL x, kPt G X x ⟶ₑ kT G (x.eval f)) := by
  eff_intro' D A δ G R X f x
  eff_apply evalT D A δ G R X ⊤ f x trivial <;> eff

@[scoped effect] lemma sectionT :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      ALL U : X.X.Opens, INPUT f : Γ(X.X, U), ALL x, kPt G X x ⟶ₑ
        ALL _ : x.support ∈ U, kT G (x.eval (X.X.rawOf U f))) := by
  eff

@[scoped effect] lemma globalT :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      INPUT f : Γ(X.X, ⊤), ALL x, kPt G X x ⟶ₑ kT G (x.evalΓ f)) := by
  simp only [← Scheme.pt.eval_rawOf_top]
  eff

lemma introSection :
    Can (ER R, ESCH R X, INPUT U : X.X.Opens, ALL f : Γ(X.X, U),
      (SYMBOLICPT R X A ρ G x _h,
        ALL _ : x.support ∈ U, kT G (x.eval (X.X.rawOf U f))) ⟶ₑ getE f) := by
  eff_intro' R X U f
  eff_rep
  eff_apply introReg <;> eff

lemma introGlobal :
    Can (ER R, ESCH R X, ALL f : Γ(X.X, ⊤),
      (SYMBOLICPT R X A ρ G x _h, kT G (x.evalΓ f)) ⟶ₑ getE f) := by
  eff_intro' R X f
  eff_apply introSection
  · eff
  · eff
  · eff
  · simp only [Scheme.pt.eval_rawOf_top]; eff

/-! ## Action of arbitrary morphisms -/

lemma introFull :
    Can (ER R, ESCH R X, RR S, SCH S Y, getE (arity Y) ⟶ₑ
      ALL f : X.X ⟶ Y.X,
        (SYMBOLICPT R X A ρ G x _h, kPt G Y (f.pt x)) ⟶ₑ fullMapData X Y f) := by
  eff_intro' R X S Y f
  eff_split
  · eff_apply introMapData <;> eff
  · eff_intro s
    eff_apply introGlobal
    · eff
    · eff
    · simp only [Scheme.pt.evalΓ_adj,Scheme.pt.pt_comp]
      eff

@[scoped effect 400] lemma fullSp :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      RR S, SCH S Y, ALL f, fullMapData X Y f ⟶ₑ
        ALL x, kPt G X x ⟶ₑ kSp G (Y.π.pt (f.pt x))) := by
  eff_intro' D A δ G R X S Y f +hf x s
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.evalΓ_adj]
  eff

/-! ## Base scheme -/

lemma schemeData_eq {R : Type} [CommRing R] [ERep R] (X : SchFT R) [AGFrame X] :
    schemeData X = (getE (arity X) ∧ₑ epp (ker X)) :=
  rfl

@[scoped effect high] lemma baseArity :
    Can (RR R, getE (arity (base (Sp R)))) := by
  eff_intro' R
  eff_change getE (0 : ℕ)
  eff

@[scoped effect] lemma baseData :
    Can (ER R, schemeData (base (Sp R))) := by
  eff_intro' R
  rw [schemeData_eq]
  eff_split
  · eff
  · eff_symbolic
    unfold ker graph
    eff_intro' A ρ G a
    eff_kvia True
    · eff
    · exact ⟨fun _ => ⟨Sp.pt ρ, Scheme.pt.pt_id _, trivial,trivial⟩,fun _ => trivial⟩

@[scoped effect high] lemma baseNames :
    Can (SL D A δ G, ALL (R : Type) [CommRing R],
      ALL x, kNames G (base (Sp R)) x) := by
  simp only [kNames_eq]
  eff_intro' D A δ G R x a
  eff_change kP (G.snoc a) True
  eff

@[scoped effect high] lemma baseSp :
    Can (SYMB D A δ G, RR R, ALL s : (Sp R).pt A,
      kSp G s ⟶ₑ kSp G ((base (Sp R)).π.pt s)) := by
  eff_intro' D A δ G R s
  rw [show (base (Sp R)).π.pt s = s from Scheme.pt.pt_id _]
  eff

@[scoped effect] lemma cartSp :
    Can (SYMB D A δ G, RR R, RR S, INPUT u : Sp R ⟶ Sp S,
      ALL (X : SchFT R) (Y : SchFT S) (a : Cart u X Y) (x : X.X.pt A),
        kSp G (X.π.pt x) ⟶ₑ kSp G (Y.π.pt (a.hom.pt x))) := by
  eff_intro' D A δ G R S u X Y a x
  rw [← Scheme.pt.pt_comp,a.over,Scheme.pt.pt_comp]
  eff

end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective

open Symbolic

lemma FullMapAPI.assemblyStep : FullMapAPI where
  over := by
    eff_intro' R S X Y u f h
    eff_apply introFull
    · eff
    · eff
    · eff
    eff_intro' A ρ G x _
    eff_split
    · eff
    · rw [← Scheme.pt.pt_comp,h,Scheme.pt.pt_comp]; eff
  hom := by
    eff_intro' R X Y f
    eff_apply introFull <;> eff
  cart := by
    eff_intro' R S X Y u a
    eff_apply introFull <;> eff
  id := by
    eff_intro' R X
    eff_apply introFull
    · eff
    · eff
    · eff
    · simp only [Scheme.pt.pt_id]; eff
  comp := by
    eff_intro' R S T X Y Z f g
    eff_apply introFull
    · eff
    · eff
    · eff
    · simp only [Scheme.pt.pt_comp]; eff
  pi := by
    eff_intro' R X
    eff_apply introFull <;> eff

end OAI.NumberTheory.Transcendence.Effective

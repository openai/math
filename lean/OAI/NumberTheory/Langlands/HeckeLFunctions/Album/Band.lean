module

public import OAI.NumberTheory.Langlands.CohomDance

/-!
# Pullback on twists of album coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album


open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

/-- An internally graded CDGA of coefficients with album actions. -/
structure Band (A : Album k G H) where
  V (P : _) : CDGA ℂ (A.D P).Test
  a (P : _) : InternalAlg (V P)
  upper (P : _) : (a P).Upper
  pull {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) :
    ((V Q).str Y).Hom ((V P).str X)
  pres {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) :
    ((a Q).gr Y).Degree ((a P).gr X) 0 (pull j).toLinearMap
  up {P : _} {X Y : (A.D P).Test} (u : X ⟶ Y) (x) : pull (.up u) x = (V P).res u x
  comp {P Q R : _} {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}
    (i : A.Hop X Y) (j : A.Hop Y Z) (x) : pull i (pull j x) = pull (i.thenDo j) x

namespace Band

variable (B : A.Band)

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

def chord : A.Chord (fun P => (B.V P).coeff.toSys) where
  map j := (B.pull j).toLinearMap
  up := B.up
  comp := B.comp

/-- Induced CDGA on the quotient. -/
abbrev down : CDGA ℂ r.site.Test where
  obj X := (B.V P).obj (r.up X)
  str X := (B.V P).str (r.up X)
  res u := B.pull (r.hop u)
  res_id X x := DFunLike.congr_fun ((r.sys B.chord).res_id X) x
  res_comp := (r.sys B.chord).res_comp

def inner : InternalAlg (B.down r) where
  gr X := (B.a P).gr (r.up X)
  res _ := B.pres _
  spin _ := (B.a P).spin _
  d _ := (B.a P).d _
  one t _ := (B.a P).one t _
  mul t _ := (B.a P).mul t _

variable (E : Twist Γ)

/-- Quotient coefficients twisted by E. -/
abbrev field := r.deck.tags.coeff E (B.down r).coeff
def internal : Internal (B.field r E) :=
  r.deck.tags.internal E (B.inner r).toInternal

lemma inner_upper : (B.inner r).Upper :=
  fun _ _ _ _ hx => B.upper P hx

lemma high : (B.internal r E).Upper :=
  r.deck.tags.upper E (B.inner_upper r)

abbrev top := (B.high r E).top r.site.J
abbrev total := AbsH r.site.J (B.field r E)

def onIncl : ((B.down r).pull r.incl.functor).Hom (B.V P) where
  app _ := .id _
  natural u x := (r.res_incl B.chord u x).symm

def intoIncl : (B.V P).Hom ((B.down r).pull r.incl.functor) where
  app _ := .id _
  natural u x := r.res_incl B.chord u x

def eval (l : E →L[ℂ] ℂ) : Cycle ((B.field r E).pull r.incl.functor) (B.V P).coeff 0 :=
  (B.onIncl r).cycle.pre (r.deck.plain.atL l (B.down r).coeff)

lemma eval_app (l X x) : (B.eval r E l).app X x = x l := rfl

lemma eval_rev (l) (x : AbsH (A.D P).J ((B.field r E).pull r.incl.functor)) :
    Hyper.H.post (B.intoIncl r).cycle (Hyper.H.post (B.eval r E l) x) =
      Hyper.H.post (r.deck.plain.atL l (B.down r).coeff) x := by
  rw [Hyper.H.post_post]; exact DFunLike.congr_fun (Hyper.H.post_congr rfl (fun _ _ => rfl)) x

/-- Slice of restriction upstairs. -/
def slice (l : E →L[ℂ] ℂ) :
    B.total r E →ₗ[ℂ] AbsH (A.D P).J (B.V P).coeff :=
  Hyper.H.transport r.incl.lifts (B.eval r E l)

lemma pull_eq_iff (x y : B.total r E) :
    Hyper.H.pull r.incl.lifts x = Hyper.H.pull r.incl.lifts y ↔
      ∀ l, B.slice r E l x = B.slice r E l y :=
  ⟨fun h l => congrArg (Hyper.H.post (B.eval r E l)) h, fun h =>
    r.deck.plain.ext (fun l => by
      rw [← B.eval_rev,← B.eval_rev]
      exact congrArg _ (h l))⟩

lemma pull_top_iff (i) (x : B.total r E) :
    Hyper.H.pull r.incl.lifts x ∈ ((B.high r E).pull r.incl.functor).top (A.D P).J i ↔
      ∀ l, B.slice r E l x ∈ (B.upper P).top (A.D P).J i := by
  constructor
  · exact fun hx l => Internal.Upper.post_top (f := B.eval r E l) ((B.high r E).pull _) _
      (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl) hx
  · intro hx
    apply (r.deck.plain.top_iff (B.inner_upper r) i _).mpr
    intro l
    rw [← B.eval_rev]
    exact Internal.Upper.post_top (B.upper P) _ (fun _ => Grade.degree_id) (hx l)

variable {r s E} {F : Twist Δ}

def along (b : r.Step s) :
    ((B.down s).pull b.F.functor).Hom (B.down r) where
  app X := B.pull (b.along X)
  natural := (b.onSys B.chord).natural

variable {b : r.Step s} {u : F →L[ℂ] E}

def arrow (h : b.Allow u) :
    Cycle ((B.field s F).pull b.F.functor) (B.field r E) 0 :=
  h.fits.cycle (B.along b).cycle

def transport (h : b.Allow u) : B.total s F →ₗ[ℂ] B.total r E :=
  Hyper.H.transport b.F.lifts (B.arrow h)

lemma arrow_pres (h : b.Allow u) :
    ((B.internal s F).pull b.F.functor).Pres (B.internal r E) (B.arrow h) :=
  fun X => TwistBy.degree _ (B.pres (b.along X)) _

/-- A morphism intertwining album actions. -/
structure Hom (B C : A.Band) where
  app (P : _) : (B.V P).Hom (C.V P)
  pres (P : _) : (B.a P).Pres (C.a P).toInternal (app P).cycle
  natural {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) (x) :
    C.pull j ((app Q).app Y x) = (app P).app X (B.pull j x)

namespace Hom

variable {B} {C : A.Band} (f : B.Hom C) (r E)

def down : (B.down r).Hom (C.down r) where
  app X := (f.app P).app (r.up X)
  natural u := f.natural (r.hop u)

def cycle : Cycle (B.field r E) (C.field r E) 0 :=
  r.deck.tags.cycle E (f.down r).cycle

lemma internal : (B.internal r E).Pres (C.internal r E) (f.cycle r E) :=
  fun X => TwistBy.degree E (f.pres P (r.up X)) _

def post : B.total r E →ₗ[ℂ] C.total r E := Hyper.H.post (f.cycle r E)

lemma slice_post (l x) :
    C.slice r E l (f.post r E x) = Hyper.H.post (f.app P).cycle (B.slice r E l x) := by
  simp only [post,slice,Hyper.H.transport,LinearMap.comp_apply]
  rw [Hyper.H.pull_post,Hyper.H.post_post,Hyper.H.post_post]
  exact DFunLike.congr_fun (Hyper.H.post_congr rfl (fun _ _ => rfl)) _

lemma post_transport (h : b.Allow u) (x) :
    f.post _ _ (B.transport h x) = C.transport h (f.post s F x) := by
  simp only [post,transport,Hyper.H.transport,LinearMap.comp_apply]
  rw [Hyper.H.pull_post,Hyper.H.post_post,Hyper.H.post_post]
  refine DFunLike.congr_fun (Hyper.H.post_congr rfl (fun X _ => LinearMap.ext fun l => ?_)) _
  exact (f.natural (b.along X) _).symm

end Hom
end Band
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album

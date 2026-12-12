module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Products

/-! # Wide pullback of coefficient systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

namespace Wide

variable [Finite ι] {A B : Coeffs.{0,0} S} {U : ι → Coeffs.{0,0} S}
  (u : ∀ i, (U i).Hom B)

-- tuple of all components
abbrev slot (B : Coeffs.{0,0} S) (U : ι → Coeffs.{0,0} S) :=
  fun o : Option ι => Option.rec (motive := fun _ => Coeffs.{0,0} S) B U o

abbrev base (B : Coeffs.{0,0} S) (U : ι → Coeffs.{0,0} S) :
    (Pi.obj (slot B U)).Hom B :=
  Pi.π (slot B U) none

abbrev leg (B : Coeffs.{0,0} S) (U : ι → Coeffs.{0,0} S) (i) :
    (Pi.obj (slot B U)).Hom (U i) :=
  Pi.π (slot B U) (some i)

def err (i) := (u i).comp (leg B U i) - base B U

def errAll := Pi.lift _ (err u)

def K := (ker (errAll u)).cx

def incl : (K u).Hom (Pi.obj (slot B U)) := (ker (errAll u)).ι

def p : (K u).Hom B := (base B U).comp (incl u)

def v (i) : (K u).Hom (U i) := (leg B U i).comp (incl u)

lemma square (i j z n x) :
    eval (u i) j z n (eval (v u i) j z n x) = eval (p u) j z n x := by
  apply sub_eq_zero.mp
  have h : eval (errAll u) j z n x.val = 0 := x.property
  exact congrFun h i

lemma ext {j z n x y}
    (h : eval (p u) j z n x = eval (p u) j z n y)
    (g : ∀ i, eval (v u i) j z n x = eval (v u i) j z n y) : x = y :=
  Subtype.ext (funext (fun
    | none => h
    | some i => g i))

def liftGr (f : Graded A B) (g : ∀ i, Graded A (U i))
    (h : ∀ i j z n x, eval (u i) j z n ((g i).f j z n x) = f.f j z n x) :
    Graded A (K u) :=
  kerGr (errAll u) (Pi.liftGr (slot B U) (fun o =>
    Option.rec (motive := fun k => Graded A (slot B U k)) f g o))
    (fun j z n x => funext fun i => sub_eq_zero.mpr (h i j z n x))
def lift (f : A.Hom B) (g : ∀ i, A.Hom (U i))
    (h : ∀ i j z n x, eval (u i) j z n (eval (g i) j z n x) = eval f j z n x) :
    A.Hom (K u) :=
  hom (liftGr u (grade f) (fun i => grade (g i)) h)
    (fun j z _ _ e x =>
      ext u ((point f j z).comm e x) (fun i => (point (g i) j z).comm e x))

lemma square_hom (i) : (u i).comp (v u i) = p u := by
  apply Coeffs.Hom.ext; intro j; apply CxSh.Hom.ext; intro z
  exact Cx.Hom.ext (square u i j z)

end Wide

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-! Requesting bundle links. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
variable {A B : W.Bundle}

variable (P)


section
variable {obj : W.C.Obj} {loc : ∀ v, Tower (W.motion v)}
  (a : R.Bundle X X') (h : RC.Fits a)
  (c : P.cold.Link X obj)
  (k : ∀ v, (P.hot v).Link (X' (std v.1)) (loc v))

@[implicit_reducible]
def face (a : R.Bundle X X') (h : RC.Fits a)
    (c : P.cold.Link X obj)
    (k : ∀ v, (P.hot v).Link (X' (std v.1)) (loc v)) : W.Face :=
  let o := P.contourLaw.exists_red a h c k
  ⟨⟨obj,loc,o.choose,o.choose_spec.1⟩, fun v => (k v).base⟩

def seed : P.Seed a (P.face a h c k) :=
  ⟨c,k,h, fun _ => rfl, (P.contourLaw.exists_red a h c k).choose_spec.2⟩

end

/-- Canonical link from seed. -/
def link [W.Sound] {F} (s : P.Seed a F) : P.Link a (P.coat s).bundle :=
  ⟨s,.refl _⟩


variable [R.Sound] [R.IsFree]

theorem bar (_ : RCPortal V W) (a : R.Bundle X X') (h : RC.Fits a) (v : FinPlace K) :
    Bar (G.res t.bar) (X' (std v.1)) :=
  ⟨X.dim,a.free (V.has v.1),h.dim⟩

/-- Seed on root shape. -/
def origin (a : R.Bundle X X') (h : RC.Fits a) :=
  P.seed a h (P.cold.root _ h.dim)
    (fun v => (P.hot v).root _ (P.bar a h v))

theorem has [W.Sound] (a : R.Bundle X X') (h : RC.Fits a) :
    ∃ A, Nonempty (P.Link a A) :=
  ⟨_,⟨P.link (P.origin a h)⟩⟩

end OAI.NumberTheory.ShaFiniteness.RCPortal

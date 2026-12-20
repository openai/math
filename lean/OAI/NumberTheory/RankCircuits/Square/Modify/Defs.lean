/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.PortalProd
public import OAI.NumberTheory.RankCircuits.Square.WC.Free

public import OAI.NumberTheory.RankCircuits.Rich.Mask

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

/-- Double-depth bar. -/
abbrev Roof.double {G : Scale} (t : Roof G) : Roof G :=
  { t with bar := 2 * t.bar, bar_bounds := by constructor <;> rtrop }

theorem Roof.res_double {G : Scale} (t : Roof G) :
    G.res t.double.bar = 2 * G.res t.bar := by
  change G.res (2 * t.bar) = _
  rtrop

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

/-- Data for a new bundle: an old bundle and valid middle-lattice
portals at all retained primes. -/
structure Cover (W : Curve C H t.double) (X : C.Obj) (X' : HPrime → H.Obj) where
  hot : HPrime → H.Obj
  root : W.Bundle X hot
  way : ∀ p, Portal (hot p) (X' p)
  legal_out : Legal X'
  legal_way' : Legal way
  valid {p : HPrime} : p ∈ t.primes → (way p).Valid (G.res t.bar)

namespace Cover

abbrev space (W : Curve C H t.double) :=
  (lawSpace (HPrime → H.Obj)).prod
    (W.space.prod ((lawSpace HPrime).hom (Portal.space H)))

instance : Law (Cover W X X') (space W) :=
  Law.pull (β := Σ h, W.Bundle X h × (∀ p, Portal (h p) (X' p))) (fun a => ⟨a.hot,a.root,a.way⟩)

instance : AllLegal (Cover W X X') :=
  ⟨fun a I => ⟨a.root.legal_hot I, legal_all a.root I, a.legal_way' I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ C _ H _ t W) := by
  legal_intro I X hX X' hX' hot hhot a ha P hP l hl r hr v hv
  exact ⟨hhot,ha,hP⟩

@[legal] theorem legal_hot : Legal (@hot G _ C _ H _ t W) := by
  legal_intro I X hX X' hX' P hP
  exact hP.1

@[legal] theorem legal_root : Legal (@root G _ C _ H _ t W) := by
  legal_intro I X hX X' hX' P hP
  exact hP.2.1

@[legal] theorem legal_way : Legal (@way G _ C _ H _ t W) := by
  legal_intro I X hX X' hX' P hP
  exact hP.2.2

variable (a : Cover W X X') (b : Cover W Y Y')

abbrev prod : Cover W (X ×ₕ Y) (fun p => X' p ×ₕ Y' p) := by
  have : Legal X' := a.legal_out
  have : Legal Y' := b.legal_out
  exact
    { hot := fun p => a.hot p ×ₕ b.hot p
      root := a.root ×ᵥ b.root
      way := fun p => (a.way p).prod (b.way p)
      legal_out := by legal
      legal_way' := by legal
      valid := fun hp => (a.valid hp).prod (b.valid hp) }

def gainAt (U : X.Sub) (p : HPrime) :=
  ((a.way p).cross (a.root.red p U)).dim - (3 * G.res t.bar / 2) * U.dim

def gain (U : X.Sub) := Scale.sumOn t.pays (a.gainAt U)

def mark' (U : X.Sub) := a.root.mark U + a.gain U

def red' (p : HPrime) (U : X.Sub) := (a.way p).send (a.root.red p U)

@[legal] theorem legal_prod : Legal (@prod G _ C _ H _ t W) := by unfold prod; legal
@[legal] theorem legal_gainAt : Legal (@gainAt G _ C _ H _ t W) := by unfold gainAt; legal
@[legal] theorem legal_gain : Legal (@gain G _ C _ H _ t W) := by unfold gain; legal
@[legal] theorem legal_mark' : Legal (@mark' G _ C _ H _ t W) := by unfold mark'; legal
@[legal] theorem legal_red' : Legal (@red' G _ C _ H _ t W) := by unfold red'; legal

theorem legal_gains (U : X.Sub) : Legal (a.gainAt U) := by
  have : Legal X' := a.legal_out
  legal

def Passes (g : ∀ p, a.hot p ⟶ₕ b.hot p) (f' : ∀ p, X' p ⟶ₕ Y' p) :=
  ∀ p ∈ t.primes, (a.way p).Maps (b.way p) (g p) (f' p)

attribute [rich_unfold] Portal.cross Portal.send

variable {I : NSA.Obj.{3}} {x : I → C.Obj} {y : I → HPrime → H.Obj}
  {f : ∀ i, Cover W (x i) (y i)} {U : ∀ i, (x i).Sub}

@[rich] theorem twoway_gainAt {p : I → HPrime} (hx : Petit x) (hy : Petit y)
    (hf : Petit f) (hp : Petit p) (hu : Richly U) :
    TwoWay (fun i => (f i).gainAt (U i) (p i)) := by
  have := W.fertile
  have := W.warm
  unfold gainAt
  rich

@[rich] theorem twoway_gain (hx : Petit x) (hy : Petit y)
    (hf : Petit f) (hu : Richly U) :
    TwoWay (fun i => (f i).gain (U i)) := by
  unfold gain Scale.sumOn
  rich

end Cover

/-- Modification from depth 2B to B. Each new bundle locally
chooses middle lattices. -/
def modified (W : Curve C H t.double) : Curve C H t where
  Bundle := Cover W
  space := Cover.space W
  mark' := Cover.mark'
  red' := Cover.red'
  prod' := Cover.prod
  Arrow' a b f f' := ∃ g, a.root.Arrow b.root f g ∧ a.Passes b g f'
  legal_hot' := Cover.legal_out
  legal_mark' := Cover.legal_mark'
  legal_red' := Cover.legal_red'
  legal_prod' := Cover.legal_prod
  fertile := W.fertile
  warm := W.warm
  reward_mark' := by unfold Cover.mark'; rich
  rich_red' := by
    have := W.warm
    unfold Cover.red'
    rich

namespace Cover

variable (a : Cover W X X') (b : Cover W Y Y')

/-- The bundle. -/
def label : W.modified.Bundle X X' := a

@[legal] theorem legal_label : Legal (@label G _ C _ H _ t W) := by
  legal_intro I X hX X' hX' a ha
  exact ha

theorem prod_label : (a.label ×ᵥ b.label) = (a.prod b).label := rfl

theorem mark_label (U : X.Sub) :
    a.label.mark U = a.root.mark U + a.gain U := rfl

theorem red_label (p : HPrime) (U : X.Sub) :
    a.label.red p U = (a.way p).send (a.root.red p U) := rfl

theorem arrow {f g f'} (h : a.root.Arrow b.root f g)
    (hp : a.Passes b g f') : a.label.Arrow b.label f f' := ⟨_,h,hp⟩

theorem arrow_label {f f'} :
    a.label.Arrow b.label f f' ↔ ∃ g, a.root.Arrow b.root f g ∧ a.Passes b g f' := Iff.rfl

theorem exists_label (a : W.modified.Bundle X X') :
    ∃ c : Cover W X X', a = c.label := ⟨a,rfl⟩

end Cover
end Curve
end OAI.NumberTheory.RankCircuits.Square

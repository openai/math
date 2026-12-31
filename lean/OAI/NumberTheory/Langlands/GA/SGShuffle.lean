module

public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-! Interchange in symmetric monoidal groupoids. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GA

open scoped SG

variable {G : SG}

/-- Middle-four interchange. -/
def shuffle (W X Y Z : G) :
    GA ((W ⋄₉ X) ⋄₉ (Y ⋄₉ Z)) ((W ⋄₉ Y) ⋄₉ (X ⋄₉ Z)) :=
  assoc _ _ _ ≫₉
    id W ⊗₉ ((assoc X Y Z).inv ≫₉ braid X Y ⊗₉ id Z ≫₉ assoc Y X Z) ≫₉
    (assoc _ _ _).inv

section

/- Coherence certificates -/

structure Route (X Y : Ctx G) (f : GA X.gobj Y.gobj) where
  via : X.Iso Y
  eq : via.gcoh _root_.id = f

namespace Route

open Ctx.Iso

variable {X Y Z W : Ctx G}

def seq {f : GA X.gobj Y.gobj} {g : GA Y.gobj Z.gobj}
    (p : Route X Y f) (q : Route Y Z g) : Route X Z (f ≫₉ g) :=
  ⟨p.via.trans q.via, by rw [gcoh_trans, p.eq, q.eq]⟩

def inv {f : GA X.gobj Y.gobj} (p : Route X Y f) : Route Y X f.inv :=
  ⟨p.via.symm, by rw [gcoh_symm, p.eq]⟩

def tensor {f : GA X.gobj Y.gobj} {g : GA Z.gobj W.gobj}
    (p : Route X Y f) (q : Route Z W g) : Route (X.pair Z) (Y.pair W) (f ⊗₉ g) :=
  ⟨p.via.pair q.via, by rw [gcoh_pair, p.eq, q.eq]⟩

def i (X : Ctx G) : Route X X (id X.gobj) := ⟨.refl _, by exact gcoh_refl ..⟩
def a (X Y Z : Ctx G) :
    Route ((X.pair Y).pair Z) (X.pair (Y.pair Z)) (.assoc X.gobj Y.gobj Z.gobj) :=
  ⟨.assoc .., by exact gcoh_assoc ..⟩
def b (X Y : Ctx G) : Route (X.pair Y) (Y.pair X) (.braid X.gobj Y.gobj) :=
  ⟨.braid .., by exact gcoh_braid ..⟩
def l (X : Ctx G) : Route (.pair .one X) X (.lUnit X.gobj) :=
  ⟨.lunit .., by exact gcoh_lunit ..⟩
def r (X : Ctx G) : Route (.pair X .one) X (.rUnit X.gobj) :=
  ⟨.runit .., by exact gcoh_runit ..⟩

def s (W X Y Z : Ctx G) :
    Route ((W.pair X).pair (Y.pair Z)) ((W.pair Y).pair (X.pair Z))
      (shuffle W.gobj X.gobj Y.gobj Z.gobj) :=
  seq (a W X _) (seq
    (tensor (i W) (seq (a X Y Z).inv (seq (tensor (b X Y) (i Z)) (a Y X Z))))
    (a _ _ _).inv)

theorem check {f g : GA X.gobj Y.gobj} (p : Route X Y f) (q : Route X Y g)
    (h : ∀ i, p.via i = q.via i) : f = g :=
  p.eq.symm.trans ((congrArg (fun e => gcoh e _root_.id) (Ctx.Iso.ext h)).trans q.eq)

end Route
end

open Route

local infixr:80 " » " => Route.seq
local infixr:81 " ⊠ " => Route.tensor

theorem shuffle_braid (W X Y Z : G) :
    shuffle W X Y Z ≫₉ braid _ _ = braid W X ⊗₉ braid Y Z ≫₉ shuffle X W Z Y :=
  check (s (.leaf W) (.leaf X) (.leaf Y) (.leaf Z) » b _ _)
    (b _ _ ⊠ b _ _ » s _ _ _ _) (by rintro ((_|_)|(_|_)) <;> rfl)

theorem shuffle_assoc (X Y Z U V W : G) :
    shuffle (X ⋄₉ Y) Z (U ⋄₉ V) W ≫₉ shuffle X Y U V ⊗₉ id _ ≫₉ assoc _ _ _ =
    assoc X Y Z ⊗₉ assoc U V W ≫₉ shuffle _ _ _ _ ≫₉ id _ ⊗₉ shuffle Y Z V W :=
  check
    (s _ (.leaf Z) _ (.leaf W) »
      s (.leaf X) (.leaf Y) (.leaf U) (.leaf V) ⊠ i _ » a _ _ _)
    (a _ _ _ ⊠ a _ _ _ » s _ _ _ _ » i _ ⊠ s _ _ _ _)
    (by rintro (((_|_)|_)|((_|_)|_)) <;> rfl)

theorem shuffle_shuffle (W X Y Z : G) :
    shuffle W X Y Z ≫₉ shuffle W Y X Z = .id _ :=
  check (s (.leaf W) (.leaf X) (.leaf Y) (.leaf Z) » s _ _ _ _) (i _)
    (by rintro ((_|_)|(_|_)) <;> rfl)

theorem shuffle_lUnit (X Y : G) :
    shuffle G.one X G.one Y ≫₉ lUnit G.one ⊗₉ id _ ≫₉ lUnit _ =
    lUnit X ⊗₉ lUnit Y :=
  check (s .one (.leaf X) .one (.leaf Y) » l _ ⊠ i _ » l _)
    (l _ ⊠ l _) (by rintro ((_|_)|(_|_)) <;> first | rfl | contradiction)

theorem shuffle_rUnit (X Y : G) :
    shuffle X G.one Y G.one ≫₉ id _ ⊗₉ rUnit G.one ≫₉ rUnit _ =
    rUnit X ⊗₉ rUnit Y :=
  check (s (.leaf X) .one (.leaf Y) .one » i _ ⊠ r _ » r _)
    (r _ ⊠ r _) (by rintro ((_|_)|(_|_)) <;> first | rfl | contradiction)

end OAI.NumberTheory.Langlands.GA

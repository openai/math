module
public import OAI.NumberTheory.Langlands.CatLimit

/-!
# Finite-path condition for Rees dominance

Protocol seam. A family of charges deforms through short exact sequences
to endpoints in the heart, after iterated ultralimit. `Carries`.
Statement-only API (`Prop`), in additive category language.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open Filter
open scoped Ac

variable {X : Type*}

/-- Quiver values; no composition obligations. Vertices can be articles and
edges earned motions between them, so one may compare different earnings
without choosing cross-motion-coherent representatives. -/
structure Track (E : X → X → Type*) (C : Ac.{0}) where
  obj : X → C
  map {x y} : E x y → Mor (obj x) (obj y)

variable {E : X → X → Type*} {C D : Ac.{0}} {J : Type*}

namespace Track

structure Hom (f g : Track E C) where
  app (x) : Mor (f.obj x) (g.obj x)
  natural {x y} (e : E x y) : f.map e ≫ₐ app y = app x ≫ₐ g.map e

structure Iso (f g : Track E C) where
  app (x) : IsoA (f.obj x) (g.obj x)
  natural {x y} (e : E x y) : f.map e ≫ₐ (app y).hom = (app x).hom ≫ₐ g.map e

def Iso.hom {f g : Track E C} (h : Iso f g) : Hom f g :=
  ⟨fun x => (h.app x).hom, h.natural⟩

def post (f : Track E C) (F : AF C D) : Track E D where
  obj x := F (f.obj x)
  map e := F.map (f.map e)


/-- One pullback step, replacing the extension over l by one over the *same*
l through a chosen endomorphism (only the resulting short exact sequence
is required). Either sign convention via the components. -/
def Bounce [Abel C] (f g l : Track E C) : Prop :=
  ∃ (a : Hom g f) (b : Hom g l) (c : Hom f l) (d : Hom l l),
    ∀ x, ShortExactA (bip.lift (a.app x) (b.app x)) (bip.desc (c.app x) (d.app x))

end Track

def PBPath [Abel C] (δ : J → Track E C) : Track E C → Track E C → Prop :=
  Relation.ReflTransGen fun f g => Nonempty (Track.Iso f g) ∨ ∃ j, f.Bounce g (δ j)

-- Naming: use these abbreviations for brevity, not required.
abbrev stagePlan {T : Type} (U : UFrame T) (C : Ac.{0}) [Abel C] [Measured C] :=
  U.ranked (fun _ => C)

abbrev stage [Serre.Available.{0}] {T : Type} (U : UFrame T)
    (C : Ac.{0}) [Abel C] [Measured C] :=
  (stagePlan U C).cat

variable [Abel C] [Measured C] {P T : Type}

namespace Track

/-- Pointwise cost remains bounded. -/
def Fits (U : UFrame T) (f : T → Track E C) :=
  ∀ x, (stagePlan U C).ok (fun t => (f t).obj x)

@[instance_reducible]
def seq (U : UFrame T) (f : T → Track E C) (h : Fits U f) : Track E (stagePlan U C).Seq where
  obj x := (stagePlan U C).seqObj (fun t => (f t).obj x) (h x)
  map e := (stagePlan U C).seqMor _ _ (fun t => (f t).map e)

variable [Serre.Available.{0}]

def limit (U : UFrame T) (f : T → Track E C) (h : Fits U f) : Track E (stage U C) :=
  (seq U f h).post (stagePlan U C).q

def diag (U : UFrame T) (f : Track E C) : Track E (stage U C) :=
  limit U (fun _ => f) (fun _ => ⟨_, Eventually.of_forall (fun _ => le_rfl)⟩)

end Track

/-- `δ` deforms to `ω`. Typical usage: δ over rational apertures;
ω final reading after iterated ultralimit (T year, P partition).
For each aperture j and fixed year, need a finite deformation from δ j
into the partition-stage category. The *auxiliary* charges in its steps
may be any of the δ on the same articles and using the same edges. -/
def Carries [Serre.Available.{0}] (V : UFrame P) (U : UFrame T)
    (δ : J → Track E C) (ω : J → Track E (stage U (stage V C))) : Prop :=
  ∀ j, ∃ (last : T → Track E (stage V C)) (h : Track.Fits U last),
    (∀ t, PBPath (fun k => (δ k).diag V) ((δ j).diag V) (last t)) ∧
    Nonempty (Track.Iso (Track.limit U last h) (ω j))

end OAI.NumberTheory.Langlands.LatticeModifications.Rees

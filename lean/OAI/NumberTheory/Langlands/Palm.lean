module

public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShootTape
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool

/-!
# Palm crossing calculus — raw syntax

Annual crossings of wire families. These are compatible with tensor and
packet operations and with active arrows. No boundedness required. The
calculus will track crossings on the nose, e.g., relating a literal packet
placement to a tensor by which we shall lift the active comparison.

Like strips, the raw ingredients are row-wise with loose endpoints
(matching identifications modulo eventual literal equality). The row
qualification can vary from construction to construction, so arbitrary
strips/crossings can be combined.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type}

/-- A lot minus its hedge. -/
structure Cruise (K : Ac) [Tensor K] (I : Type) where
  U : UFrame I
  M : Machine I
  v : Viewer M
  wires (i : I) : TFun K (M.N i)

namespace Cruise
variable (x : Cruise K I)

@[instance_reducible] def rod (i : I) : Rod K Grade :=
  ⟨x.M.bench i, _, (x.v.lamp i).eye, x.wires i, x.M.R i⟩

abbrev Cables := ∀ i, x.M.N i

abbrev Active (X Y : x.Cables) := ∀ i, (x.M.bench i).Arr (X i) (Y i)
abbrev Thin (X Y : x.Cables) := ∀ i, Mor (X i) (Y i)
abbrev act {X Y} (f : x.Thin X Y) : x.Active X Y := fun i => (x.M.bench i).F.map (f i)

abbrev unit : x.Cables := fun _ => tUnit _
abbrev zip (X Y : x.Cables) : x.Cables := fun i => X i ⊗ₒ Y i

abbrev std (A : I → K) : x.Cables := fun i => x.wires i (A i)

abbrev fee (g : I → Grade) : x.Cables := fun i => (x.M.R i).v (g i)
abbrev wire (p : Batch x.M.N) : x.Cables := fun i => x.M.wire i (p i)

end Cruise

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.cruise (x : Lot K I) : Cruise K I :=
  ⟨x.U, x.M, x.v, x.wires⟩

variable [Serre.Available.{0}]

/-- A scope with closed lenses almost everywhere. -/
structure Helm (x : Cruise K I) (y : Cruise K J) (b : x.U.Branch y.U) where
  scope : Scope x.rod b y.rod
  whole : scope.Whole
  closed : ∀ᶠ i in x.U.f, ∀ h, (scope.foot i h).lens.Closed

variable {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}
variable (H : Helm x y b)

namespace Helm

structure Fair (i : I) : Prop where
  good : H.scope.good i
  closed : (H.scope.foot i good).lens.Closed

lemma fair : ∀ᶠ i in x.U.f, H.Fair i := by
  filter_upwards [H.whole, H.closed] with _ a t
  exact ⟨a, t a⟩

abbrev foot (i) (h : H.Fair i) := H.scope.foot i h.good

structure Knot (i) (h : H.Fair i) where
  left : x.M.N i
  right : y.Cables
  cross : (H.foot i h).lens.Cross left right

end Helm

structure Palm (X : x.Cables) (X' : y.Cables) where
  row (i) (h : H.Fair i) : H.Knot i h
  hit : ∀ᶠ i in x.U.f, ∀ h, (row i h).left = X i ∧
          ∀ᶠ j in (b.over i).f, (row i h).right j = X' j

structure Folio (p : Batch x.M.N) (p' : Batch y.M.N) where
  row (i) (h : H.Fair i) : (H.foot i h).lens.Pkt Grade
  hit : ∀ᶠ i in x.U.f, ∀ h, (row i h).left = p i ∧
          ∀ᶠ j in (b.over i).f, (row i h).right j = p' j

structure Bud (a : Grain x.M.N) (a' : Grain y.M.N) where
  aux : Palm H a.aux a'.aux
  sync : ∀ᶠ i in x.U.f, ∀ᶠ j in (b.over i).f, (a.atom i).g = (a'.atom j).g

namespace Helm

@[instance_reducible] def unit : Palm H x.unit y.unit where
  row i h := ⟨_, _, (H.foot i h).lens.unit⟩
  hit := .of_forall fun _ _ => ⟨rfl, .of_forall fun _ => rfl⟩

@[instance_reducible] def std (A : I → K) : Palm H (x.std A) (y.std (A ∘ b.base)) where
  row i h := ⟨_, _, (H.foot i h).src.cross (A i)⟩
  hit := .of_forall fun i _ => ⟨rfl, by
    filter_upwards [b.back i] with _ e; subst i; rfl⟩

end Helm

variable {H : Helm x y b}
variable {X Y : x.Cables} {X' Y' : y.Cables}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}
variable {a c : Grain x.M.N} {a' c' : Grain y.M.N}

@[instance_reducible] def Palm.zip (r : Palm H X X') (s : Palm H Y Y') :
    Palm H (x.zip X Y) (y.zip X' Y') where
  row i h := ⟨_, _, (H.foot i h).lens.tensor (r.row i h).cross (s.row i h).cross⟩
  hit := by
    filter_upwards [r.hit, s.hit] with i a c
    intro h
    refine ⟨congrArg₂ tObj (a h).1 (c h).1, ?_⟩
    filter_upwards [(a h).2, (c h).2] with _ e f
    exact congrArg₂ tObj e f

@[instance_reducible] def Folio.mul (r : Folio H p p') (s : Folio H q q') :
    Folio H (p.mul q) (p'.mul q') where
  row i h := (r.row i h).mul (s.row i h)
  hit := by
    filter_upwards [r.hit, s.hit] with i a c
    intro h
    refine ⟨congrArg₂ Pkt.mul (a h).1 (c h).1, ?_⟩
    filter_upwards [(a h).2, (c h).2] with _ e f
    exact congrArg₂ Pkt.mul e f

namespace Bud

variable (r : Bud H a a')

@[instance_reducible] def row (i) (h : H.Fair i) : (H.foot i h).lens.Atom Grade :=
  ⟨(a.atom i).g, _, _, (r.aux.row i h).cross⟩

lemma hit : ∀ᶠ i in x.U.f, ∀ h, (r.row i h).left = a.atom i ∧
          ∀ᶠ j in (b.over i).f, (r.row i h).right j = a'.atom j := by
  filter_upwards [r.aux.hit, r.sync] with i hi hg
  intro h
  refine ⟨congrArg (Atom.mk _) (hi h).1, ?_⟩
  filter_upwards [(hi h).2, hg] with _ e f
  exact congrArg₂ Atom.mk f e

@[instance_reducible] def box : Folio H a.box a'.box where
  row i h := .single (r.row i h)
  hit := by
    filter_upwards [r.hit] with _ hi
    intro h
    exact ⟨congrArg Pkt.single (hi h).1, (hi h).2.mono fun _ => congrArg Pkt.single⟩

@[instance_reducible] def wr (s : Palm H X X') : Bud H (a.wr X) (a'.wr X') :=
  ⟨r.aux.zip s, r.sync⟩

@[instance_reducible] def wl (s : Palm H X X') : Bud H (a.wl X) (a'.wl X') :=
  ⟨s.zip r.aux, r.sync⟩

end Bud

/-- Literal repetition of tokens along the branch. -/
@[instance_reducible] def repeated (a : Grain x.M.N) (a' : Grain y.M.N)
    (r : Palm H a.aux a'.aux) (sync : a'.w = a.w ∘ b.base) :
    Bud H a a' :=
  ⟨r, .of_forall fun i => by
    filter_upwards [b.back i] with j hj
    subst i
    exact congrArg deg ((congrFun sync j).symm)⟩

@[instance_reducible] def Cruise.grain (x : Cruise K I) (a : Grain (fun _ : I => K)) :
    Grain x.M.N := ⟨a.w, a.width, x.std a.aux⟩

@[instance_reducible] def Helm.seed (H : Helm x y b) (a : Grain (fun _ : I => K)) :
    Bud H (x.grain a) (y.grain (rep b.base a)) :=
  repeated _ _ (H.std _) rfl

@[instance_reducible] def Folio.wire (r : Folio H p p') :
    Palm H (x.wire p) (y.wire p') where
  row i h := ⟨_, _, (H.foot i h).grade.via h.closed (r.row i h)⟩
  hit := by
    filter_upwards [r.hit] with i hi
    intro h
    exact ⟨congrArg (x.M.wire i) (hi h).1,
      (hi h).2.mono fun _ => congrArg (y.M.wire _)⟩

/-- The match at crossings of two raw wires, up to denominator. -/
def Palm.Sail (r : Palm H X X') (s : Palm H Y Y') (f : x.Active X Y)
    (p : y.Active X' X') (g : y.Active X' Y') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ f₀ p₀ g₀,
    (H.foot i h).lens.Sail (r.row i h).cross (s.row i h).cross f₀ p₀ g₀ ∧
    f₀ ≍ f i ∧ ∀ᶠ j in (b.over i).f, p₀ j ≍ p j ∧ g₀ j ≍ g j

/-- The match at crossings of two raw wires. -/
def Palm.Rel (r : Palm H X X') (s : Palm H Y Y')
    (f : x.Active X Y) (g : y.Active X' Y') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ f₀ g₀,
    (H.foot i h).lens.Rel (r.row i h).cross (s.row i h).cross f₀ g₀ ∧
    f₀ ≍ f i ∧ ∀ᶠ j in (b.over i).f, g₀ j ≍ g j

/-- Passive match. -/
def Palm.Pas (r : Palm H X X') (s : Palm H Y Y') (f : x.Thin X Y) (g : y.Thin X' Y') :=
  r.Rel s (x.act f) (y.act g)

/-- A match of tapes. -/
def Folio.Trades (r : Folio H p p') (s : Folio H q q')
    (f : Tape x.M p q) (g : Tape y.M p' q') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ f₀ g₀,
    (H.foot i h).grade.MatRel (r.row i h) (s.row i h) f₀ g₀ ∧
    f₀ ≍ f.val i ∧ ∀ᶠ j in (b.over i).f, g₀ j ≍ g.val j

/-- A match of shots. -/
def Bud.Trades (r : Bud H a a') (s : Bud H c c')
    (f : Shoot x.M a c) (g : Shoot y.M a' c') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ f₀ g₀,
    (H.foot i h).grade.EntRel (r.row i h) (s.row i h) f₀ g₀ ∧
    f₀ ≍ f.val i ∧ ∀ᶠ j in (b.over i).f, g₀ j ≍ g.val j

def Bud.Sail (r : Bud H a a') (s : Bud H c c') (f : Shoot x.M a c)
    (p : y.Active a'.aux a'.aux) (g : Shoot y.M a' c') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, ∃ f₀ p₀ g₀,
    (H.foot i h).grade.EntSail (r.row i h) (s.row i h) f₀ p₀ g₀ ∧
    f₀ ≍ f.val i ∧ ∀ᶠ j in (b.over i).f, p₀ j ≍ p j ∧ g₀ j ≍ g.val j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT ArithmeticShtukas.Galley Filter

variable [Serre.Available.{0}] {K : Ac} [Tensor K] {I J : Type} {x : Lot K I} {y : Lot K J}
variable {b : x.U.Branch y.U}
variable (H : Helm x.cruise y.cruise b)

abbrev galleyProjector : Projector x y b := ⟨H.scope⟩

namespace Projector.Strip

variable {u : (galleyProjector H).Band} {p : Batch x.M.N} {p' : Batch y.M.N}
    (s : Strip u p p')

open Classical in
def folio : Folio H p p' where
  row i h := if hi : u.atRow i then s.pkt i hi else
    .single ⟨0, _, _, (H.foot i h).lens.unit⟩
  hit := by
    filter_upwards [u.large] with i hi
    intro h
    rw [dite_eq_left hi]
    exact ⟨s.left i hi, s.right i hi⟩

theorem folio_row (i) (h) (hi : u.atRow i) :
    (s.folio H).row i h = s.pkt i hi :=
  dite_eq_left hi

end Projector.Strip
end OAI.NumberTheory.Langlands.LatticeModifications.Emission


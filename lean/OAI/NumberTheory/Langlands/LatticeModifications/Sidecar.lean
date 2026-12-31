module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Scope
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Specializing through a lens: spectator compatibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac
variable {I : Type} {U : UFrame I}

section
variable [Serre.Available.{0}]
namespace Heart.Clasp
variable {H : I → Heart} {G : Ac.{0}} {E : AF G (step U H).C}
    {X Y Z : G} {X' Y' Z' : ∀ i, (H i).C}
    {x : Clasp E X X'} {y : Clasp E Y Y'} {z : Clasp E Z Z'}

private theorem turn
    {e : IsoA Y X} {e' : ∀ i, IsoA (Y' i) (X' i)}
    (he : y.Rel x e.hom (fun i => (e' i).hom))
    {f p f'} (hf : y.Sail z f p f') :
    x.Sail z (e.inv ≫ₐ f)
      (fun i => (e' i).inv ≫ₐ p i ≫ₐ (e' i).hom)
      (fun i => (e' i).inv ≫ₐ f' i) := by
  have h : y.map x (fun i => (e' i).hom) ≫ₐ x.map y (fun i => (e' i).inv) = aid _ := by
    simp [← map_seq]
  have k : x.map y (fun i => (e' i).inv) ≫ₐ y.map x (fun i => (e' i).hom) = aid _ := by
    simp [← map_seq]
  constructor
  · rw [map_seq x y, map_seq y y]
    exact Mor.IsIso.seq ⟨_,k,h⟩ (hf.isIso.seq ⟨_,h,k⟩)
  · rw [map_seq x y, map_seq y y, lift_seq x y, ← he.inv,
      Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc _ (x.map y _), h, Mor.aid_seq, hf.eq,
      ← map_seq]

end Heart.Clasp

namespace Lens
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {v : B.Eye H} {v' : ∀ i, (B' i).Eye (H' i)}
  {L : Lens v U v'}
  {X Y Z : B.N} {X' Y' Z' : ∀ i, (B' i).N}
  {x : L.Cross X X'} {y : L.Cross Y Y'} {z : L.Cross Z Z'}
  {e : IsoA Y X} {e' : ∀ i, IsoA (Y' i) (X' i)}

private theorem turn
    (he : L.Pas y x e.hom (fun i => (e' i).hom))
    {f p f'} (hf : L.Sail y z f p f') :
    L.Sail x z (B.F.map e.inv ≫ₐ f)
      (fun i => (B' i).F.map (e' i).inv ≫ₐ p i ≫ₐ (B' i).F.map (e' i).hom)
      (fun i => (B' i).F.map (e' i).inv ≫ₐ f' i) := by
  simp only [sail_iff, Bench.Eye.map_seq]
  exact Heart.Clasp.turn (x := L.clasp x) (y := L.clasp y)
    (e := v.eval.iso e) (e' := fun i => (v' i).eval.iso (e' i)) he hf.clasp

namespace Grade
variable {G : Type} [AddCommGroup G] {g : G}
  {R : Graded B.N G} {R' : ∀ i, Graded (B' i).N G}
  {C : L.Grade R R'}
  {f : Car R B.A g Y Z} {p : ∀ i, (B' i).Arr (Y' i) (Y' i)}
  {f' : ∀ i, Car (R' i) (B' i).A g (Y' i) (Z' i)}

private theorem turn
    (he : L.Pas y x e.hom (fun i => (e' i).hom))
    (hf : C.CarSail y z f p f') :
    C.CarSail x z ((Car.pure R B.A (B.F.map e.inv)).thenTo f (zero_add _))
      (fun i => (B' i).F.map (e' i).inv ≫ₐ p i ≫ₐ (B' i).F.map (e' i).hom)
      (fun i => (Car.pure _ _ ((B' i).F.map (e' i).inv)).thenTo (f' i) (zero_add _)) := by
  simp only [CarSail, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc, Car.eta_act]
  exact Lens.turn he hf.arr

end Grade
end Lens
end

variable {K : Ac.{0}} [Tensor K] {G : Type} [AddCommGroup G]

/-- Seat augmented by spectator. -/
abbrev Atom.sidecar (c : Atom K G) (a : K) : Atom K G :=
  ⟨c.g, c.aux ⊗ₒ a⟩

namespace Emission.Rod

variable (x : Rod K G)

/-- Before restoring through the wires tensor constraint. -/
abbrev twinned (c : Atom K G) (a : K) := (x.atom c).sidecar (x.wires a)

abbrev buckle (c : Atom K G) (a : K) := x.B.F.iso (x.wires.mul c.aux a)

variable (c d : Atom K G)

abbrev tether (a : K) :
    Ent x.gear x.B.A (x.twinned c a) (x.atom (c.sidecar a)) :=
  .ofEq _ _ rfl (x.buckle c a).hom

abbrev untether (a : K) :
    Ent x.gear x.B.A (x.atom (c.sidecar a)) (x.twinned c a) :=
  .ofEq _ _ rfl (x.buckle c a).inv

abbrev joinCar (f : x.entry c d) (a : K) :
    Ent x.gear x.B.A (x.twinned c a) (x.twinned d a) :=
  f.whiskR (x.wires a)

/-- Whiskered and conjugated. -/
def sideEntry (f : x.entry c d) (a : K) :
    x.entry (c.sidecar a) (d.sidecar a) :=
  (x.untether c a).seq ((x.joinCar c d f a).seq (x.tether d a))

def sidePeg (p : x.peg c) (a : K) :
    x.peg (c.sidecar a) :=
  (x.buckle c a).inv ≫ₐ x.B.A.wr p (x.wires a) ≫ₐ (x.buckle c a).hom

theorem side_pure (p : x.peg c) (a : K) :
    x.sideEntry c c (x.pure c p) a =
      x.pure (c.sidecar a) (x.sidePeg c p a) := by
  have h : x.joinCar c c (x.pure c p) a =
      Ent.ofEq _ _ rfl (x.B.A.wr p (x.wires a)) := by
    rw [joinCar, pure, Ent.ofEq, Car.whiskR_regrade, Car.whiskR_pure, Ent.ofEq]
  rw [sideEntry, h, tether, untether, Ent.ofEq_seq, Ent.ofEq_seq]
  rfl

private theorem side_formula (f : x.entry c d) (a : K) :
    x.sideEntry c d f a =
      (Car.pure _ _ (x.buckle c a).inv).thenTo
        ((x.joinCar c d f a).thenTo
          (Car.pure _ _ (x.buckle d a).hom) (add_zero _))
        (zero_add _) := by
  rw [sideEntry, untether, tether, Ent.ofEq, Ent.ofEq, Ent.seq, Ent.seq,
    Car.regrade_thenTo, Car.thenTo_regrade]

abbrev sidePush {a b : K} (u : Mor a b) :
    x.entry (c.sidecar a) (c.sidecar b) :=
  .ofEq _ _ rfl (x.B.F.map (x.wires.map (c.aux ◁ₐ u)))

end Emission.Rod

namespace Emission.Foot
variable [Serre.Available.{0}]
    {x : Rod K G} {y : I → Rod K G} {F : Foot x U y}
    {c d : Atom K G}

theorem Sail.side {f p g} (h : F.Sail c d f p g) (a : K) :
    F.Sail (c.sidecar a) (d.sidecar a)
      (x.sideEntry c d f a) (fun i => (y i).sidePeg c (p i) a)
      (fun i => (y i).sideEntry c d (g i) a) := by
  have hw := (Lens.Grade.EntSail.car h).whiskR (F.src.cross a)
  have he := F.grade.pure _ _ (F.src.mul d.aux a).rel
  simp only [Rod.side_formula]
  exact Lens.Grade.turn (F.src.mul c.aux a) (hw.thenTo he (add_zero _))

theorem sail_push (F : Foot x U y) (c) {a b : K} (u : Mor a b) :
    F.Sail (c.sidecar a) (c.sidecar b) (x.sidePush c u)
      (fun _ => aid _) (fun i => (y i).sidePush c u) := by
  have ha := (F.src.map (c.aux ◁ₐ u)).rel
  have hb : F.grade.CarSail _ _
      (Car.pure _ _ (x.B.F.map (x.wires.map (c.aux ◁ₐ u))))
      _ (fun i => Car.pure _ _ ((y i).B.F.map ((y i).wires.map (c.aux ◁ₐ u)))) :=
    Lens.Rel.sail (Lens.Grade.CarRel.arr (F.grade.pure _ _ ha))
  exact hb.regrade _

end Emission.Foot

namespace Emission.Scope
open Filter
variable [Serre.Available.{0}] {J : Type} {V : UFrame J}
  {x : I → Rod K G} {y : J → Rod K G} {b : U.Branch V}
  {S : Scope x b y} {c d : I → Atom K G}

theorem Sail.side {f p g} (h : S.Sail c d f p g) (a : K) :
    S.Sail (fun i => (c i).sidecar a) (fun i => (d i).sidecar a)
      (fun i => (x i).sideEntry _ _ (f i) a)
      (fun j => (y j).sidePeg _ (p j) a)
      (fun j => (y j).sideEntry _ _ (g j) a) := by
  filter_upwards [h] with i hi
  intro w
  refine ((hi w).side a).congr ?_ ?_ <;>
    filter_upwards [b.back i] with j e <;> subst i <;> simp

theorem sail_push (S : Scope x b y) (c : I → Atom K G)
    {a a' : K} (u : Mor a a') :
    S.Sail (fun i => (c i).sidecar a) (fun i => (c i).sidecar a')
      (fun i => (x i).sidePush _ u) (fun _ => aid _)
      (fun j => (y j).sidePush _ u) := by
  refine .of_forall fun i w => ?_
  refine ((S.foot i w).sail_push _ u).congr ?_ ?_ <;>
    filter_upwards [b.back i] with j e <;> subst i <;> simp

end Emission.Scope

end OAI.NumberTheory.Langlands.LatticeModifications

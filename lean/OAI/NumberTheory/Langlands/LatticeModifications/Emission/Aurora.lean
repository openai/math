module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Flint
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Spark

/-!
# Literal global wires through a lens

Two seam conditions used for JP:
* Track an arrow under lens as-is (`WireRel`);
* Track a daily pair for Blade (`Aurora`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {G : Type} [AddCommGroup G]
variable {I J : Type}

abbrev Rod.wire (r : Rod K G) := r.B.Global r.wires

variable [Serre.Available.{0}]

namespace Foot
variable {x : Rod K G} {U : UFrame I} {y : I → Rod K G}
    (F : Foot x U y)

def WireRel (X Y : K) (f : x.wire X Y) (g : ∀ i, (y i).wire X Y) : Prop :=
  F.lens.Rel (F.src.cross X) (F.src.cross Y) f g

variable {F} {c d : Atom K G}

theorem WireRel.sail (e : c.g = d.g) {f g}
    (h : F.WireRel c.aux d.aux f g) :
    F.Sail c d (Ent.ofEq _ _ e f) (fun _ => aid _) (fun i => Ent.ofEq _ _ e (g i)) :=
  Lens.Rel.sail (F.grade.ent_ofEq (F.atom c) (F.atom d) e h)

end Foot

namespace Scope
variable {U : UFrame I} {V : UFrame J}
    {x : I → Rod K G} {b : U.Branch V} {y : J → Rod K G}
    (S : Scope x b y)

/-- Compatibility on one arrow, old and new. -/
def WireRel (X Y : I → K)
    (f : ∀ i, (x i).wire (X i) (Y i))
    (g : ∀ j, (y j).wire (X (b.base j)) (Y (b.base j))) : Prop :=
  ∀ᶠ i in U.f, ∀ h : S.good i, (S.foot i h).WireRel (X i) (Y i) (f i)
    (b.slice (fun i j => (y j).wire (X i) (Y i)) g i)

variable {S} {c d : I → Atom K G}

theorem WireRel.sail (e : ∀ i, (c i).g = (d i).g) {f g}
    (h : S.WireRel (fun i => (c i).aux) (fun i => (d i).aux) f g) :
    S.Sail c d (fun i => Ent.ofEq _ _ (e i) (f i)) (fun _ => aid _)
      (fun j => Ent.ofEq _ _ (e _) (g j)) := by
  filter_upwards [h] with i hi
  intro k
  apply ((hi k).sail (e i)).congr
  all_goals
    filter_upwards [b.back i] with j eq
    subst i
    simp

variable (S)
    (R : ∀ j, (y j).B.Flint (y j).wires)
    (t : ∀ j, (y j).B.S.Region)

/-- Old through day, plus issuance of any spectator outside the indicated legal region. -/
def Aurora : Prop :=
  ∀ᶠ i in U.f, ∀ h : S.good i, Lens.Alight (S.foot i h).src R ∧
    (S.foot i h).lens.Issues ⊥ (fun j => (t j)ᶜ)

end Scope

namespace Projector
open PIT

variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
    {P : Projector x y b}
    {R : ∀ j, (y.rod j).B.Flint (y.rod j).wires}
    {t : ∀ j, (y.rod j).B.S.Region}

private theorem sees_of_aurora (a : P.scope.Aurora R t) :
    ∃ k : P.Twins, ∀ᶠ i in x.U.f, ∀ h : P.scope.good i,
      Lens.Sees (P.scope.foot i h).src R (k i h) := by
  classical
  let pick : P.Twins := fun i h =>
    if hi : Lens.Alight (P.scope.foot i h).src R then hi.sees.choose else twin _
  refine ⟨pick, ?_⟩
  filter_upwards [a] with i hi
  intro h
  simpa only [pick, dite_eq_left (hi h).1] using (hi h).1.sees.choose_spec

structure Daily (y : Lot K J)
    (R : ∀ j, (y.rod j).B.Flint (y.rod j).wires)
    (t : ∀ j, (y.rod j).B.S.Region)
    (X Y : J → K)
    (f g : ∀ j, (y.rod j).wire (X j) (Y j)) : Prop where
  pair : ∀ᶠ j in y.U.f, R j (X j) (Y j) (f j) (g j)
  supports_f : ∀ᶠ j in y.U.f, (y.rod j).B.s.Supports (t j) (f j)
  supports_g : ∀ᶠ j in y.U.f, (y.rod j).B.s.Supports (t j) (g j)


set_option backward.isDefEq.respectTransparency.types false in
theorem shines_of_aurora (a : P.scope.Aurora R t)
    (c d : Grain (fun _ : I => K))
    (e : ∀ i, (c.atom i).g = (d.atom i).g)
    {f g : ∀ j, (y.rod j).wire (c.aux (b.base j)) (d.aux (b.base j))}
    (h : Daily y R t _ _ f g)
    (F G : y.Arrow (rep b.base c) (rep b.base d))
    (hf : ∀ j, F.shoot j = Ent.ofEq _ _ (by exact e (b.base j)) (f j))
    (hg : ∀ j, G.shoot j = Ent.ofEq _ _ (by exact e (b.base j)) (g j)) :
    ∃ k : P.Twins, Shines k c d F G := by
  obtain ⟨k,hk⟩ := sees_of_aurora a
  refine ⟨k, ?_⟩
  filter_upwards [a,hk,b.eventually_iff.mp h.pair,
    b.eventually_iff.mp h.supports_f,b.eventually_iff.mp h.supports_g]
    with i ai ki pair sf sg
  intro hi
  let T := P.scope.foot i hi
  let M i j := (y.rod j).wire (c.aux i) (d.aux i)
  have glow : T.lens.Gleam (k i hi) (T.src.cross (c.aux i)) (T.src.cross (d.aux i))
      (b.slice M f i) (b.slice M g i) := by
    refine (ki hi).gleam (ai hi).1 ?_ (ai hi).2 ?_
    · filter_upwards [pair,b.back i] with j hj eq
      subst i
      simpa using hj
    · filter_upwards [sf,sg,b.back i] with j hj hj' eq
      subst i
      simpa using And.intro hj hj'

  apply Lens.Gleam.ae
    (T.grade.gleam_ofEq (k i hi) (T.atom (c.atom i)) (T.atom (d.atom i)) (e i) glow)
  all_goals
    filter_upwards [b.back i] with j eq
    subst i
    simp only [shot, UFrame.Branch.slice_base, hf, hg]
    rfl

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission

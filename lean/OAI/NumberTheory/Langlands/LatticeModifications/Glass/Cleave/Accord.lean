module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.SplitsRAM

/-!
# Cleaving sales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

variable {X : Role U r} (s : Cleave X) (b : Audio f C P v) (N : Stand r.v Z)

def offer : Aerial.Sends (s.left.aerial b) (s.right.aerial b) (X.aerial b) :=
  ⟨fun i => (s.solder b i).inv⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma job {A D : Badges} {i} {x : r.poses A i} {y : r.poses D i}
    (hy : y.Projects x) (sub : A ⊆ D) {β z}
    (h : ⟨i, y⟩ ∈ N.jobs r D β z) :
    ⟨i, x⟩ ∈ N.jobs r A β z := by
  refine ⟨hy.inside h.1 sub, fun k hk => ?_⟩
  rw [← hy.pair]
  exact h.2 k _

lemma accord [U.CI] (hl : s.left.Rich b N) (hr : s.right.Rich b N)
    (hx : X.Rich b N) {z} (hz : z ∈ wing N.cone) (t : Tint)
    (u w : ℝ) :
    ((s.offer b).split v).Sees (s.left.board b N t z u)
      (s.right.board b N t z w) (X.board b N t z (u+w)) := by
  have g : Capsule.Splits (s.left.play b t) (s.right.play b t) (X.play b t)
      U (s.solder b) (s.left.jobs v N z) (s.right.jobs v N z) (X.jobs v N z) := by
    refine ⟨.of_forall (s.mass b t), .of_forall (fun i p h => ?_)⟩
    have x := p.projects_restrict (A := s.left.A) s.left_slots
    have y := p.projects_restrict (A := s.right.A) s.right_slots
    exact ⟨_, _, job N x s.cat.left h, job N y s.cat.right h, s.merge b t x y⟩
  exact g.pays (hl.track hz t) (hl.sold hz t) (hr.track hz t) (hr.sold hz t)
    (hx.track hz t) (hx.sold hz t) u w

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave

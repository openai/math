module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Rhyme

/-!
# Beads combined on-syllable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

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
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

namespace Cleave

variable {X : Role U r} (s : Cleave X) (b : Audio f C P v)

lemma cent (i) :
    X.cent b i = s.left.cent b i * s.right.cent b i := by
  have := s.mass b 0 i
  simp only [Role.play_zero] at this
  exact this

lemma buck (i) : X.buck b i = s.left.buck b i * s.right.buck b i := by
  have he : X.grid f i = s.left.grid f i * s.right.grid f i := by
    unfold Role.grid Station.facets
    rw [← s.cat.eq, Finset.prod_union s.cat.disj]
    rfl
  rw [← Role.cent_grid, ← Role.cent_grid, ← Role.cent_grid, s.cent b, he, mul_mul_mul_comm]

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

def chime (h : ℝ) {i} (x : s.left.Tile b i) (y : s.right.Tile b i) : X.Tile b i :=
  enamel (s.solder b i) (v.width i * h) x y

variable {s b}

omit [GenericKit.{0}] [VelocityKit.{0}] in
private lemma fits {A D : Badges} (x : Plays A k) (e : Plays D k)
    {i} (m : Pass N i) (w) {d z : Badge → Offset S.n F} (hx : ∀ j ∈ A, z j = d j) :
    (m.sock e w z).Projects (m.sock x w d) where
  slots := by rw [x, e]
  pair j := by rw [x.slot j]; rfl
  offset := hx

structure Round (s : Cleave X) (b : Audio f C P v) (k : ℕ)
    (r t u : Tint) : Prop where
  e : Plays X.A k
  x : Plays s.left.A k
  y : Plays s.right.A k
  l : s.left.Rhymes b r u
  r' : s.right.Rhymes b t u


namespace Round

variable {t z u : Tint} (g : s.Round b k t z u)
    {h : ℝ} {i : I} (hh : 0 ≤ h) (hw : v.width i * h ≤ v.W i)
include g hh hw

lemma bead (m : Pass N i) (x) (d e a : Badge → Offset S.n F)
    (ha : ∀ j ∈ s.left.A, a j = d j) (hb : ∀ j ∈ s.right.A, a j = e j) :
    s.chime b h (s.left.bead b g.x t h m x d) (s.right.bead b g.y z h m x e) =
      X.bead b g.e u h m x a := by
  rw [g.l.bead b, g.r'.bead b]
  refine (enamel_tail _ (mul_nonneg (v.width_pos i).le hh) hw le_rfl le_rfl _ _).trans ?_
  rw [add_sub_cancel_right]
  exact congrArg (genTail _ _) (s.merge b u (fits g.x g.e m x ha) (fits g.y g.e m x hb))

lemma dots (m : Pass N i) (x) {p q}
    (hp : p ∈ s.left.dotsAt b g.x t h m x)
    (hq : q ∈ s.right.dotsAt b g.y z h m x) :
    s.chime b h p q ∈ X.dotsAt b g.e u h m x := by
  obtain ⟨d, hd, rfl⟩ := hp
  obtain ⟨e, he, rfl⟩ := hq
  let a j := if j ∈ s.left.A then d j else e j
  have ha (j) (hj : j ∈ s.left.A) : a j = d j := ite_eq_left hj
  have hb (j) (hj : j ∈ s.right.A) : a j = e j :=
    ite_eq_right (fun h => Finset.disjoint_left.mp s.cat.disj h hj)
  refine ⟨a, ?_, (g.bead hh hw _ _ _ _ _ ha hb).symm⟩
  intro j hj
  rw [← s.cat.eq, Finset.mem_union] at hj
  rcases hj with hj | hj
  · rw [ha _ hj]
    exact hd _ hj
  · rw [hb _ hj]
    exact he _ hj

end Round
end Cleave

end OAI.NumberTheory.Langlands.LatticeModifications.Glass

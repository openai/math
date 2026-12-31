module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave.Accord
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Counter

/-!
# Consuming plain roles at counter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio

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

variable (r : Station I l y) (b : Audio f C P v)

abbrev counter : BoxOffice C r v :=
  r.counter b.q (f.gears S.chassis) P v

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] in
lemma valid {A} (ha : r.Valid U A) : (b.counter r).valid A :=
  (Role.plain ha).valid_real b

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] in
lemma rectangles {A} (ha : r.Valid U A) (E : Era r.v Z J) (z j c u w) :
    (b.counter r).rectangles E z A (b.valid r ha) j c u w =
      (Role.plain ha).board b ((E.batch j).stand c) 0 ((E.R j*u) • z) w := by
  rw [Role.board, Role.surface_zero]
  rfl

lemma accord [U.CI] {N : Stand r.v Z} {A B G}
    {ha : r.Valid U A} {hb : r.Valid U B} {hg : r.Valid U G}
    (h : CatWords A B G)
    (hl : (Role.plain ha).Rich b N) (hr : (Role.plain hb).Rich b N)
    (hx : (Role.plain hg).Rich b N)
    {z} (hz : z ∈ wing N.cone) (t : Tint) (u w : ℝ) :
    (((b.counter r).split h).split v).Sees ((Role.plain ha).board b N t z u)
      ((Role.plain hb).board b N t z w) ((Role.plain hg).board b N t z (u+w)) := by
  let s : Cleave (Role.plain hg) := ⟨A, B, h, (fun hn => (hn rfl).elim), ha, hb⟩
  exact s.accord b N hl hr hx hz t u w

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio

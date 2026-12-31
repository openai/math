module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han.Blocks

/-!
# Bells: pricing block grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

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

open Han

variable {X : Role U r} {b : Audio f C P v} {k : ℕ} {N : Plinth r.v k} {a : Badge}
  {G : N.Grille} {z : S.clock.Osc → ℝ} {s : Tint} {o : X.Pearls f s}

variable (e : Plays X.A k) (T : Kiosk U X.A a G v.width z) (j : X.Jewelry b s o)

def gridBuy (H : ℝ) (q : Teeth S I) :=
  ((X.aerial b).sound v).capture ((bells e T q).tape j H)

variable (w : Tempo r U N X.A a) {H : ℝ}
include w

lemma gridShows (hh : 0 ≤ H) {q c} (size : GoodTeeth r U a q c) :
    ((X.aerial b).sound v).Shows ((bells e T q).tape j H) (gridBuy e T j H q) :=
  ((bells e T q).stickers (Jewelry.sample T j e w size) j hh).charged.shows

lemma gridTile (hh : 0 ≤ H) {q c} (size : GoodTeeth r U a q c)
    {Y : Type*} {l : Finset Y} {g c'} (shape : ∀ y, GoodTeeth r U a (g y) c')
    (tile : Tiles q l g) :
    gridBuy e T j H q ≤ l.sup (fun y => gridBuy e T j H (g y)) := by
  classical
  have h (f : Finset Y) :
      ((X.aerial b).sound v).Shows (f.sup (fun y => (bells e T (g y)).tape j H))
        (f.sup (fun y => gridBuy e T j H (g y))) := by
    induction f using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact Sound.shows_bot _
    | @insert y f _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact (gridShows e T j w hh (shape y)).sup ih
  refine (gridShows e T j w hh size).mono (h l) (.of_forall fun i => ?_)
  refine Finset.sup_le fun lab _ => ?_
  obtain ⟨y, hy, he⟩ := tile i (digits lab.2) (fun x => (lab.2 x).2)
  let lab' : T.Labels (g y) i := (lab.1, fun x => ⟨_, he x⟩)
  change (bells e T q).roll j H i lab ≤ _
  have eq : (bells e T q).roll j H i lab = (bells e T (g y)).roll j H i lab' := by
    unfold Bells.roll
    exact congrArg (fun p : Pass N i => j.peel H i (p.seat e))
      (show T.token lab = T.token lab' from rfl)
  rw [eq]
  exact le_trans (Finset.le_sup (f := (bells e T (g y)).roll j H i)
      (Finset.mem_univ lab'))
    (Finset.le_sup (f := fun y => (bells e T (g y)).tape j H) hy i)

lemma gridCost (hh : 0 ≤ H) {q c} (size : GoodTeeth r U a q c)
    {D} (sold : X.Sold b s (N.jobs r X.A v.width z) H D)
    {D' fee} (le : lower fee D ≤ D') (pos : 0 ≤ fee) :
    gap (gridBuy e T j H q) D' ≤
      X.rate * N.area * X.factor s * c ^ Fintype.card S.clock.Osc * fee := by
  have a := Jewelry.sample T j e w size
  have h : gridBuy e T j H q ≤ D := by
    by_contra bad
    obtain ⟨_, _, _, qb, lt⟩ := ((bells e T q).chimes a j hh).approx _
      (not_le.mp (mt gap_nonpos.mp bad))
    exact lt.not_ge (gap_anti_right (qb.le sold.covers) _)
  rw [mul_comm]
  have charge := ((bells e T q).stickers a j hh).charged.tail.mono (one_mul _).le
  exact (charge.le le_rfl bot_le).gap_le pos ((lower_mono fee h).trans le)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

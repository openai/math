module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Diamond
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# The unary sweep via ordinary cuts

Here we unfold all of the base repertoire needed for pricing. For
a sticker, suppose we have the displayed vault family on poses with

* dominant costs giving inclusion of high and low cuts
  on this sticker;
* costs dominating by a width giving inclusion of high in low;
* the vaults ready to read on this sticker.

These already imply the tape-level base laws required in Sweep.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open LongBridge Peak PIT Supply Wall Rees Sleeve
open scoped Ac

private theorem dead
    {C D : Ac} [Abel C] [Abel D] {F : AF C D}
    (faith : F.Faithful) {X Y : C} {V : D}
    {q : Sq V (F X)} {q' : Sq V (F Y)} {g : Mor X Y}
    (sq : q.Square q' (aid V) (F.map g))
    (le : q.hi ≤ q'.lo) :
    g = 0 := by
  apply faith
  rw [AF.map_zero]
  have h : (F.map g).push ⊤ ≤ ⊥ := sq.push_le_iff.mpr (by simpa)
  rw [← Mor.seq_aid (F.map g),← Mor.range_le_ker_iff]
  simpa using h

variable [Serre.Available.{0}]
  {I : Type} {M : Machine I} {L : Lamps M} {U : UFrame I}
  {X Y Z : Vault L} {q : Batch M.N}

lemma wire_id (U : UFrame I) (L : Lamps M) (q : Batch M.N) :
    wireMap U L (Tape.id M q) = aid _ := by
  suffices h : (Tape.id M q).map L = fun i => aid _ by
    rw [wireMap,h]
    exact (wheel U L).fuse.map_aid _
  funext i
  change (L i).eye.map (M.fire i (Mat.id _ _ (q i))) = _
  rw [Machine.fire_id,(L i).eye.map_aid]

abbrev Prev (U : UFrame I) (q : Batch M.N) (X Y : Vault L) :=
  ∀ k, X.cut U q k ≤ Y.cut U q k

theorem Prev.earns (h : Prev U q X Y) : X.Earns Y U (Tape.id M q) := by
  intro k
  rw [wire_id,Mor.aid_push]
  exact h k

section
variable (x : Ready U X q) (y : Ready U Y q)
include x y

lemma Prev.square (h : Prev U q X Y) :
    x.sq.Square y.sq (aid _) ((light U _).map (X.map Y U (Tape.id M q))) := by
  have u := Sleeve.square x y h.earns
  rw [wire_id] at u
  exact u

lemma Prev.seq (z : Ready U Z q) (h : Prev U q X Y) (k : Prev U q Y Z) :
    X.map Y U (Tape.id M q) ≫ₐ Y.map Z U (Tape.id M q) =
      X.map Z U (Tape.id M q) := by
  apply (light_sat U _).faithful
  rw [AF.map_seq]
  have hg : Prev U q X Z := fun t => (h t).trans (k t)
  apply ((h.square x y).seq (k.square y z)).unique
  erw [Mor.aid_seq]
  exact hg.square x z

lemma Prev.zero (h : Prev U q X Y)
    (kill : X.cut U q false ≤ Y.cut U q true) :
    X.map Y U (Tape.id M q) = 0 :=
  dead (light_sat U _).faithful (h.square x y)
    ((Ports.Good.sq_hi x).trans_le (kill.trans_eq (Ports.Good.sq_lo y).symm))

end

variable {A : Type} {d : WheelDial U L} {r : Roster} {S : Wall.Shape r} {x y : Pod S M}

section
variable (b : Booth A d x y) {J : Type} {T : Type*} (q : Batch M.N)
  (sketch : J → Seat x y)

/-- Vault at this pose. -/
abbrev house (a : J) : Vault L := (b.chest ((sketch a).bracket q)).vault

structure Order (ok : J → Prop) (fee : J → T → ℝ) (W : ℝ) : Prop where
  ready {a} : ok a → Ready U (house b q sketch a) q
  prev {a l} : ok a → ok l → fee l ≤ fee a →
    Prev U q (house b q sketch a) (house b q sketch l)
  kill {a l} : ok a → ok l → (∀ i, fee l i + W ≤ fee a i) →
    (house b q sketch a).cut U q false ≤ (house b q sketch l).cut U q true

variable {b q sketch}

theorem Order.sweep [GeneralizedBooleanAlgebra A] (Ω : A)
    {ok : J → Prop} {fee : J → T → ℝ} {W}
    (h : Order b q sketch ok fee W) :
    Sweep (b.bourse Ω) q sketch ok fee W where
  pays ha hl le := (h.prev ha hl le).earns
  seq ha hl hc le le' :=
    (h.prev ha hl le).seq (h.ready ha) (h.ready hl) (h.ready hc) (h.prev hl hc le')
  zero ha hl le k := (h.prev ha hl le).zero (h.ready ha) (h.ready hl) (h.kill ha hl k)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

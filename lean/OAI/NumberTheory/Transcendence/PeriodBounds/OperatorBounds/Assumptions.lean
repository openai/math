module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ElementaryActions
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Index

/-!
# OperatorBounds (assembly premise)

The tensor structure on the completed space of small presentations.
Adapted from Schanuel.Presentation HasCellAction and ../Can CellIndex;

Assuming `[OperatorBounds]`:

* `Hall C` is a `LatticeAction`, with `IsometricGates` and `Anchor` at the origin.
* `Hall.pack_scroll`: tensor formula on dense presentations.
* `Hall.val_run`: gate formula.
* `Twist.act_par`: compatibility with all active changes of coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology

variable {ι : Type}

namespace OperatorBounds
variable [ClosureTheory]

structure Oven (C : PriceSystem ι) [Wires (Hall C)] : Prop where
  market : LatticeAction (Hall C)
  vacuum : vac = hallO C unitR
  pair (X Y : Safe C.mood) :
    hallO C (X ◇ Y) = hallO C X ⊠ hallO C Y
  pack_scroll {X Y : Safe C.mood} (x : Hall C X) (y : Hall C Y)
    {p : Scroll C.mood X.bulk X} {q : Scroll C.mood Y.bulk Y}
    (hp : p.Good) (hq : q.Good) (ex : x.val = p.lat C) (ey : y.val = q.lat C) :
    ∃ r : Scroll C.mood (X ◇ Y).bulk (X ◇ Y).toFrame,
      r.Good ∧ (∀ i, r.pp i = (p.pp i).prod (q.pp i)) ∧
        (x ⊠ y).val = r.lat C
  run_val {X Y : Safe C.mood} (g : X ⇝ Y) (x : Hall C X) :
    (run g x).val = g.twist.move C x.val
  active_par {X Y X' Y' : Safe C.mood} {g : Twist X Y} {g' : Twist X' Y'} :
    g.Active C → g'.Active C → (g.par g').Active C
  act_par {X Y X' Y' : Safe C.mood} (g : Twist X Y) (g' : Twist X' Y')
    (h : g.Active C) (h' : g'.Active C) (x : Hall C X) (x' : Hall C X') :
    (g.par g').act C (active_par h h') (x ⊠ x') = g.act C h x ⊠ g'.act C h' x'

structure Done (C : PriceSystem ι) [Wires (Hall C)] : Prop extends Oven C where
  balanced {X Y : Safe C.mood} (g : X ⇝ Y) :
    Balanced (hallO C Y) (run g (hallO C X))

end OperatorBounds

class OperatorBounds : Prop extends ClosureTheory, DisplacementTheory where
  launch {ι : Type} [ClosureTheory] (C : PriceSystem ι) : ∃ _ : Wires (Hall C), OperatorBounds.Done C

variable [OperatorBounds]

namespace OperatorBounds
variable (C : PriceSystem ι)

instance wires : Wires (R := no_index (Safe C.mood)) (Hall C) :=
  letI w := (launch C).choose
  HasCellAction.changeVac w (hallO C unitR)
    ((launch C).choose_spec.vacuum)

lemma done : Done C := by
  rw [wires, HasCellAction.changeVac_eq]
  exact (launch C).choose_spec

instance : LatticeAction (R := no_index (Safe C.mood)) (Hall C) := (done C).market
instance : IsometricGates (R := no_index (Safe C.mood)) (Hall C) := LatticeAction.rig

instance : Anchor (R := no_index (Safe C.mood)) (Hall C) where
  basePt := hallO C
  base_unit := rfl
  base_pair := (done C).pair
  run_balanced := (done C).balanced

end OperatorBounds

variable {C : PriceSystem ι} {σ : Kind} {X Y X' Y' : Safe C.mood}

namespace Hall

lemma vac_eq (C : PriceSystem ι) : vac = hallO C unitR := rfl

lemma base_eq (C : PriceSystem ι) (X : Safe C.mood) : basePt X = hallO C X := rfl

lemma hallO_pair (C : PriceSystem ι) (X Y : Safe C.mood) :
    hallO C (X ◇ Y) = hallO C X ⊠ hallO C Y :=
  Anchor.base_pair (X := Hall C) X Y

lemma val_run (g : X ⇝ Y) (x : Hall C X) :
    (run g x).val = g.twist.move C x.val :=
  (OperatorBounds.done C).run_val ..

lemma pack_scroll (x : Hall C X) (y : Hall C Y)
    {p : Scroll C.mood X.bulk X} {q : Scroll C.mood Y.bulk Y}
    (hp : p.Good) (hq : q.Good) (ex : x.val = p.lat C) (ey : y.val = q.lat C) :
    ∃ r : Scroll C.mood (X ◇ Y).bulk (X ◇ Y).toFrame,
      r.Good ∧ (∀ i, r.pp i = (p.pp i).prod (q.pp i)) ∧
        (x ⊠ y).val = r.lat C :=
  (OperatorBounds.done C).pack_scroll x y hp hq ex ey

lemma good_pack (x : Hall C X) (y : Hall C Y) (h : x.val.Good) (k : y.val.Good) :
    (x ⊠ y).val.Good := by
  obtain ⟨p, hp, ex⟩ := h
  obtain ⟨q, hq, ey⟩ := k
  obtain ⟨r, hr, _, e⟩ := pack_scroll x y hp hq ex.symm ey.symm
  exact ⟨r,hr,e.symm⟩

end Hall

lemma Twist.Active.par {g : Twist X Y} {g' : Twist X' Y'}
    (h : g.Active C) (h' : g'.Active C) :
    (g.par g').Active C :=
  (OperatorBounds.done C).active_par h h'

lemma Twist.act_par (g : Twist X Y) (g' : Twist X' Y')
    (h : g.Active C) (h' : g'.Active C) (x : Hall C X) (x' : Hall C X') :
    (g.par g').act C (h.par h') (x ⊠ x') = g.act C h x ⊠ g'.act C h' x' :=
  (OperatorBounds.done C).act_par ..

lemma Mov.act_par (g : Mov X Y) (g' : Mov X' Y') (x : Hall C X) (x' : Hall C X') :
    (g.par g').act C (x ⊠ x') = g.act C x ⊠ g'.act C x' :=
  Twist.act_par g.toTwist g'.toTwist _ _ _ _

namespace AdmissibleGate
variable (C : PriceSystem ι) {X Y : Safe C.mood}

lemma active (g : X ⇝ Y) : g.twist.Active C := by
  have h := (run g (hallO C X)).same
  rw [Hall.val_run] at h
  exact h

def act (g : X ⇝ Y) (x : Zone σ C X) : Zone σ C Y :=
  g.twist.act C (g.active C) x

lemma val_act (g : X ⇝ Y) (x : Zone σ C X) : (g.act C x).val = g.twist.move C x.val := rfl

lemma act_hall (g : X ⇝ Y) (x : Hall C X) : g.act C x = run g x :=
  Zone.ext (Hall.val_run ..).symm

end AdmissibleGate

namespace Zone
variable {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {A B : Safe b.arch}

lemma toCell_run (g : A ⇝ B) (x : Hall (.arch b s p) A) :
    (run g x).toCell = run g.toDoor x.toCell := by
  apply Cell.ext
  rw [val_toCell, Hall.val_run, Cell.run_val, val_toCell]
  rfl

lemma toCell_run_ofDoor (g : MatrixIso A.post B.post) (x : Hall (.arch b s p) A) :
    (run (AdmissibleGate.ofDoor (Y := B) g) x).toCell = run g x.toCell :=
  toCell_run ..

lemma toCell_pack (x : Hall (.arch b s p) A) (y : Hall (.arch b s p) B) :
    (x ⊠ y).toCell = x.toCell ⊠ y.toCell := by
  induction x,y using Zone.induction₂ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y hx hy =>
    obtain ⟨q,hq,ex⟩ := hx
    obtain ⟨r,hr,ey⟩ := hy
    obtain ⟨u,_,pp,e⟩ := Hall.pack_scroll x y hq hr ex.symm ey.symm
    apply Cell.ext
    rw [val_toCell, e, Cell.pack_val x.toCell y.toCell (ClosureTheory.arch_rep hq s p) (ClosureTheory.arch_rep hr s p)
      ex.symm ey.symm, ← Rep.rescale_lat]
    change (u.arch s p).lat = _
    apply congrArg
    exact Rep.ext pp

end Zone
end OAI.NumberTheory.Transcendence.PeriodBounds

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak

/-! # Cargo on a kite -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Reframe
variable {R : Roster} {W : Shape R} {l : ℕ∞}
variable {X Y : Space R.k} {x : X ⟶ W.inputs}

structure Hold (A : Reframe l x) (f : Y ⟶ X) where
  input : Y ⟶ W.inputs
  act : Reframe l input
  eqv : act.Equivariant A f

def Hold.stage {A : Reframe l x} {f : Y ⟶ X} (h : A.Hold f) : Stage A :=
  ⟨_,_,_,_,h.eqv⟩

end Reframe

namespace Kite
variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ} {ι : Type}
variable (K : Kite W ι l)

structure Hold (T : Trait W) where
  y : ((Layer.plain W l).reframe T).Hold K.F.π
  s : (W.atlasAct l).Hold (K.base.s.perfection R.p ≫ inv (W.script l))
  c : (W.atlasAct l).Hold (K.base.c.perfection R.p ≫ inv (W.script l))
  q : (W.atlasAct l).Hold
    (K.base.q.perfection R.p ≫ K.base.c.perfection R.p ≫ inv (W.script l))
  d : (W.atlasAct l).Hold
    (K.base.d.perfection R.p ≫ K.base.c.perfection R.p ≫ inv (W.script l))

variable {K}

abbrev Hold.M (h : K.Hold T) : Model (Layer.plain W l) T := h.y.stage
abbrev Hold.S (h : K.Hold T) : Lug W l := h.s.stage
abbrev Hold.C (h : K.Hold T) : Lug W l := h.c.stage
abbrev Hold.Q (h : K.Hold T) : Lug W l := h.q.stage
abbrev Hold.D (h : K.Hold T) : Lug W l := h.d.stage

structure Cargo (K : Kite W ι l) (T : Trait W) (n : ℕ+) extends K.Hold T where
  polarized : toHold.M.Polarized
  blowup : IsBlowup K.F.w.ideal K.F.π
  equivariant_q : q.act.Equivariant c.act (K.base.q.perfection R.p)
  equivariant_d : d.act.Equivariant c.act (K.base.d.perfection R.p)
  equivariant_ds : d.act.Equivariant s.act (K.base.ds.perfection R.p)
  equivariant_dq : d.act.Equivariant q.act (K.base.dq.perfection R.p)
  rs : toHold.S.space ⟶ toHold.M.special.space
  rq : toHold.Q.space ⟶ toHold.M.special.space
  rs_sp : rs ≫ toHold.M.spIncl = K.F.rs
  rq_sp : rq ≫ toHold.M.spIncl = K.F.rq
  e : EStamp toHold.M.gd
  b : EStamp toHold.M.gd
  ideal : e.ideal = K.F.w.ideal.pull K.F.π
  adornS : toHold.S.Adornment
  adornQ : toHold.Q.Adornment
  s_equivariant : toHold.S.act.Equivariant toHold.M.special.act rs
  q_equivariant : toHold.Q.act.Equivariant toHold.M.special.act rq
  s_base : rs ≫ toHold.M.special.base = toHold.S.map
  q_base : rq ≫ toHold.M.special.base = toHold.Q.map
  s_closed : ClosedImm rs
  q_closed : ClosedImm rq
  cover : Set.range (ptMap rs) ∪ Set.range (ptMap rq) = Set.univ
  range : Set.range (ptMap rq) = (e.pull toHold.M.gdSp).supp
  strict : Dense (((e.pull toHold.M.gdSp).pull s_equivariant.map).suppᶜ)
  vertical : ∀ ⦃A⦄ (x : toHold.M.space A), IsUnit (toHold.M.param.val x) → e.ideal.val x = ⊤
  mul : ∀ ⦃A⦄ (x : toHold.M.space A),
    e.ideal.val x * b.ideal.val x = Ideal.span {toHold.M.param.val x ^ (n : ℕ)}
  b_range : Set.range (ptMap rs) = (b.pull toHold.M.gdSp).supp
  b_strict : Dense (((b.pull toHold.M.gdSp).pull q_equivariant.map).suppᶜ)

def Cargo.cloak {n : ℕ+} (u : K.Cargo T n) : Cloak u.M n :=
  { u with
    S := u.S, Q := u.Q, s := u.rs, q := u.rq }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

class KiteAPI (R : Roster) : Prop where
  cargo {W : Shape R} {T : Trait W} {ι : Type} {l : ℕ} {n : ℕ+} {K : Kite W ι l}
    (h : K.Strong T n) : Nonempty (K.Cargo T n)
  scalar {W : Shape R} (T : Trait W) {l : ℕ} (hl : 0 < l) (n : ℕ+) :
    ∃ (M : Model (Layer.plain W l) T) (_ : M.Polarized) (_ : IsIso M.map)
        (d : Cloak M n), ∀ ⦃A⦄ (x : M.space A), d.b.ideal.val x = ⊤

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

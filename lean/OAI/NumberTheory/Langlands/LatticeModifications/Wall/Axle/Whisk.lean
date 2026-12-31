module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Heat

/-!
# Open deformation of the wing tap: specification and fiber isolation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}

open Heat

/-- Allowed move out of the layer slice. -/
def Stir (T : Trait S) {A : R.Alg} (x y : Z.space A) : Prop :=
  ∃ α ha, Z.lift (T.input.app (Z.t.app x)) α x ha (T.allowed _) = y

lemma Stir.time {T : Trait S} {A : R.Alg} {x y : Z.space A}
    (s : Stir T x y) : Z.t.app y = Z.t.app x := by
  obtain ⟨_,_,rfl⟩ := s
  erw [Z.t_lift]

variable [NeZero Z.level]

/-- Treatment of a fresh open in heat as a tapping map. -/
structure Tapper (b : a.Float) (Z : Screen D S) (T : Trait S) where
  Y : Space R.k
  j : Y ⟶ heat b Z
  op : OpenImm j
  f : Y ⟶ Z.space
  stir {A : R.Alg} (v : Y A) : Stir T (left.app (j.app v)) (f.app v)

structure Tapper.Neat {T : Trait S} (d : D.Stone) (p : Tapper b Z T) : Prop where
  eligible : Eligible a d
  fresh (v : p.Y R.home) : Fresh d (p.j.app v)

def spun {c : S.Actor Z.level R.home} (hc : c.Fits 0)
    (x : heat b Z R.home) : Z.space R.home :=
  Z.lift 0 _ (left.app x) (hc.mul (wing_fits _ (Heat.wing.app x)).inv) (allowed_zero _)

section
variable {c : S.Actor Z.level R.home} (hc : c.Fits 0)
  {x : heat b Z R.home} {d : D.Stone}

lemma spun_start (h : At d x) :
    spun hc x = Z.lift 0 c (gate Z a.b d) hc (allowed_zero _) := by
  refine Z.lift_congr rfl ?_ h.pier
  have : Heat.wing.app x = loft.zero := congrArg Prod.snd h.start
  rw [this,wingActor_zero,inv_one,mul_one]

lemma spun_unique (ready : b.Ready) (fresh : Fresh d x)
    (e : spun hc x = Z.lift 0 c (gate Z a.b d) hc (allowed_zero _)) :
    At d x := by
  have t := congrArg Z.t.app e
  erw [spun,Z.t_lift,Z.t_lift,gate_t] at t
  have h := congrArg Z.base.app e
  erw [spun,Z.base_lift,Z.base_lift,Actor.Fits.act_mul hc (wing_fits _ _).inv,special ready t,gate_base] at h
  apply fresh.alone t
  let P := S.atlasAct Z.level
  have cancel (u) : hc.inv.act (hc.act u) = u := P.act_inv
  exact (cancel _).symm.trans ((congrArg hc.inv.act h).trans (cancel _))

end

def Whisk (b : a.Float) (Z : Screen D S) [NeZero Z.level] (T : Trait S) : Prop :=
  ∀ (c : S.Actor Z.level R.home) (hc : c.Fits 0)
    (x : heat b Z R.home) (_ : time.app x = (0 : R.Coord _))
    (s : Set (heat b Z).Pt), IsOpen s → spot x ∈ s →
    ∃ (p : Tapper b Z T) (v : p.Y R.home), p.j.app v = x ∧
      (∀ w, spot (p.j.app w) ∈ s) ∧
      ∀ w, time.app (p.j.app w) = (0 : R.Coord _) → p.f.app w = spun hc (p.j.app w)

lemma Whisk.attend [WingIsolation R] {T : Trait S} (wk : Whisk b Z T)
    (LAND : Painted (land S)) (PAIR : Painted (runway S Z.level)) (LAYER : Painted Z.space)
    (ready : b.Ready) (hair : Hair a.b a.draw Z.level) (ab : Abundant S Z.level)
    {y : Z.space R.home} (t : Z.t.app y = (0 : R.Coord _))
    (sh : spot (Z.base.app y) ∈ a.b.shade Z.level) :
    ∃ (d : D.Stone) (p : Tapper b Z T), p.Neat d ∧
      ∃! v, p.f.app v = y := by
  obtain ⟨d,hd,c,hc,e⟩ := ab.visit t sh
  obtain ⟨x,hx⟩ := exists_at ready hair d
  obtain ⟨_,op,mem,fr⟩ := hx.can_trim ready LAND PAIR LAYER hair
  obtain ⟨p,v,rfl,incl,sp⟩ := wk c hc x hx.time_zero _ op mem
  refine ⟨d,p,⟨hd,fun w => fr _ (incl w)⟩,v,
    (sp v hx.time_zero).trans ((spun_start hc hx).trans e), ?_⟩
  intro w ew
  have ts := (p.stir w).time.symm.trans ((congrArg Z.t.app ew).trans t)
  apply (Space.mono_iff_injective _).mp p.op.mono
  exact At.unique ready (spun_unique hc ready (fr _ (incl w))
    ((sp w ts).symm.trans (ew.trans e.symm))) hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

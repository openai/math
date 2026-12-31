module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine.Ignition
public import OAI.NumberTheory.Langlands.PairGather
public import OAI.NumberTheory.Langlands.UFrame.RankedFamily
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Accelerating component couplings

Definitions including the cable of the resulting run.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

open scoped Ac
open DG _root_.CategoryTheory Filter Topology BUP

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}
variable {a : Accel x K d} {ψ : ∀ i, (C i).triCat → ℝ}

local notation "P" => U.ranked A

structure Circuit (a : Accel x K d) (ψ : ∀ i, (C i).triCat → ℝ) where
  θ : ∀ i, (d i).engine.Theta (x.box.rep i)
  f : ∀ i, (d i).engine.Fuse (x.box.rep i)
  good : a.Good
  realizes : a.Realizes θ
  sound (i) : (f i).Sound (θ i) (ψ i)

namespace Circuit

variable (c : Circuit a ψ)

abbrev q := U.ranked fun i => (c.f i).env
abbrev bat := (P).obj (fun i => (c.f i).p.bat)
  ⟨1, Eventually.of_forall fun i => (c.sound i).battery.le⟩

abbrev p : Program x.box :=
  ⟨c.bat, (P).sub (c.bat ⊗ₒ x.box) fun i => (c.f i).p.cut⟩

lemma pass : (devicePlan U d).PassFamily c.q (fun i => i) (fun i => (c.f i).loc) :=
  U.pass_ranked _ fun i => (c.sound i).loc
lemma focus : (P).PassFamily c.q (fun i => i) (fun i => (c.f i).raw) :=
  U.pass_ranked _ fun i => (c.sound i).raw

abbrev up := (devicePlan U d).sendFamily c.q _ _ c.pass
abbrev loc := a.loc.seq c.up
abbrev raw := (P).sendFamily c.q _ _ c.focus

abbrev enter (v : (P).cat) :
    IsoA (c.loc (x.real v)) (c.up (a.realized v)) :=
  c.up.iso (a.wire v)

theorem enter_nat (v w : (P).cat) (f : ∀ i, Mor (v.rep i) (w.rep i)) :
    c.loc.map (x.real.map ((P).map v w f)) ≫ₐ (c.enter w).hom =
      (c.enter v).hom ≫ₐ c.q.map _ (c.up (a.realized w)) fun i =>
        (c.f i).loc.map ((d i).engine.real.map (f i)) := by
  change c.up.map _ ≫ₐ c.up.map _ = c.up.map _ ≫ₐ _
  rw [← c.up.map_seq, c.good.natural, c.up.map_seq, ULPlan.sendFamily_map]

abbrev inlet := (((tLeft c.bat).seq (tLeft x.box)).seq x.real).seq c.loc
abbrev outlet := (tLeft c.p.wire).seq c.raw

def cross (v : (P).cat) : IsoA (c.inlet v) (c.outlet v) :=
  (c.enter (x.box ⊗ₒ c.bat ⊗ₒ v)).trans
    (c.q.iso _ _ fun i => (c.f i).bridge.app (v.rep i))

theorem cross_hom (v : (P).cat) :
    (c.cross v).hom = (c.enter (x.box ⊗ₒ c.bat ⊗ₒ v)).hom ≫ₐ
      c.q.map _ (c.outlet v) fun i => ((c.f i).bridge.app (v.rep i)).hom := by
  rw [cross, IsoA.trans_hom, ULPlan.iso_hom]

def bridge : AI c.inlet c.outlet := ⟨c.cross, by
  intro _ _ k
  refine (P).natural c.inlet c.outlet (fun v => (c.cross v).hom) ?_ k
  intro v w f
  change c.loc.map (x.real.map (x.box ◁ₐ c.bat ◁ₐ _)) ≫ₐ _ =
    _ ≫ₐ c.raw.map (c.p.wire ◁ₐ _)
  rw [cross_hom, cross_hom, ← Mor.seq_assoc, ← (P).map_whiskerLeft,
    ← (P).map_whiskerLeft, ← (P).map_whiskerLeft, c.enter_nat,
    Mor.seq_assoc, Mor.seq_assoc, ULPlan.sendFamily_map]
  exact congrArg (Mor.seq (c.enter (x.box ⊗ₒ c.bat ⊗ₒ v)).hom) <|
    (c.q.map_seq _ _ _ _ _).symm.trans <|
      (c.q.map_congr (c.up _) (c.outlet w) fun i => (c.f i).bridge.natural (f i)).trans <|
        c.q.map_seq _ _ _ _ _⟩

abbrev box := a.box.post c.pass

/-- A gather of the internal observation. -/
structure Live where
  mu : K.Gather c.q fun i => (c.f i).mu
  cohom : mu.get.Cohom
  d : AT c.box.get mu.get
  carries : c.box.Carries mu (fun i => (c.f i).d) d

variable {c} (l : c.Live)

abbrev Live.delta :
    AT ((x.grid.eval s.box).seq c.loc) (a.acc.seq l.mu.get) :=
  (a.square.hom.post c.up).seq (l.d.pre a.acc)

abbrev Live.run : Run x :=
  ⟨c.p, c.q.cat,
    ⟨c.loc, c.raw, _, l.delta, c.bridge⟩⟩

end Circuit
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

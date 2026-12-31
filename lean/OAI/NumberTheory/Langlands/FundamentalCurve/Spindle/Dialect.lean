module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Retarget

/-!
# Arithmetic directly on Raw (via generic equivalence)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

section
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

@[instance_reducible]
def rawGen (U : UFrame I) (R : Arith) : Gen where
  G := Raw U R
  exact_leftG := tLeft_exact
  rank := Measured.len.toFun
  rank_exact := fun {_ _ _ _ _} h => Measured.len.add h
  rank_pos := fun {_} h => lt_of_le_of_ne (Measured.len.nonneg _) fun k => h (Measured.faithful _ k.symm)
  rank_unit := len_tUnit _
  rank_tensor := TensorMeasured.len_tObj

variable (U D) in
structure Dialect where
  ring : (rawGen U R).Over
  compat : ring.toArith.Compatible
  form {X : Clear U R} (a : Port D X) : ring.toArith.Form (amber U R X)
  degree {X : Clear U R} (a : Port D X) (ha : a.Valid) (K) :
    (form a).d K = a.d K
  plus {X Y : Clear U R} (a : Port D X) (b : Port D Y) (ha : a.Valid) (hb : b.Valid)
    (h : a.c = b.c) :
    form (a.plus b) = (form a).bip (form b)
  tensor {X Y : Clear U R} (a : Port D X) (b : Port D Y) (ha : a.Valid) (hb : b.Valid) :
    form (a.tensor b) = (form a).tensor (form b)

abbrev Dialect.A (d : Dialect U D) := d.ring.toArith

theorem Dialect.of_house {T L : Arith} [L.Compatible]
    {s : Map T L} {l : ALim U (fun _ => R) s} {v : Place R} {p : House l D v}
    (h : p.Valid) : Nonempty (Dialect U D) := by
  obtain ⟨t, ⟨i⟩⟩ := Retarget.exists_of_equiv (g := rawGen U R) l.under_isEquiv l.under_len
  refine ⟨⟨t.over, t.compatible, fun a => t.widen i (p.form a), ?_, ?_, ?_⟩⟩
  · intro X a ha K
    exact (t.widen_d i l.under_exact _ _).trans (h.degree a ha K)
  · intro X Y a b ha hb eq
    rw [h.plus a b ha hb eq]
    exact t.widen_bip i _ _
  · intro X Y a b ha hb
    rw [h.tensor a b ha hb]
    exact t.widen_tensor i _ _

open Var

variable [U.CI] {N : Ac.{0}} [Tensor N]
variable [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

variable (D π H) in
structure Transceiver extends Dialect U D where
  bench : Bench M b D
  ready : Ready π H bench
  unit (z) : π z ∈ unitary M.Mat
  continuous : Continuous π
  law : Law U D
  idle : IdleLaw U D
  dockLaw : DockLaw U D
  dock {X : Clear U R} (n : Nozzle D X) (a : Port D X) : Prop
  dock_exists {X : Clear U R} (n : Nozzle D X) : n.Valid → ∃ a, dock n a
  dock_idle (X : Clear U R) : dock (.idle D X) (.idle D X)
  dock_move {X : Clear U R} {n : Nozzle D X} {a} : dock n a → ∀ {z c}, Pace U z c →
    dock (n.move z) (a.move z)
  dock_tensor {X Y : Clear U R} {n : Nozzle D X} {m : Nozzle D Y} {a p} :
    dock n a → dock m p → dock (n.tensor m) (a.tensor p)
  dock_d {X : Clear U R} {n : Nozzle D X} {a} :
    dock n a → n.Valid → a.Valid ∧ a.c = n.c ∧ a.d = n.d

end

open Var

variable {I : Type} {U : UFrame I} {R : Arith} [R.Full] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

variable [U.CI] {N : Ac.{0}} [Tensor N]
variable [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

theorem transceiver [PortAPI] {T L : Arith} [L.Compatible] {s : Map T L}
    (p : Program s D r H π) : Nonempty (Transceiver D π H) := by
  obtain ⟨v⟩ := p.place
  obtain ⟨l⟩ := p.limit
  obtain ⟨t,ht⟩ := p.ready
  obtain ⟨h,h',d,x,hx⟩ := PortAPI.realize l p.window v
  obtain ⟨f⟩ := Dialect.of_house hx
  obtain ⟨o,w,i,m,q,k⟩ := d.dock
  exact ⟨⟨f,t,ht,p.unit,p.continuous,h,h',d,o _,w,i,m,q,k⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

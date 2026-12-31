module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Cash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Radar

/-!
# Vault

A vault after assembling geometry: scene on an inner Clear, badge calibration,
covariance, and arithmetic pricing all available.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}


structure Vault (D : R.wires.SubRightAct (TimeGroup G))
    (L : Arc M (Clear U R)) where
  π : TimeGroup G → M.Mat
  H : Radar M D L.P
  sound : H.Sound L.L L.S π
  continuous : Continuous π
  unitary (z) : π z * star (π z) = 1

namespace Vault

open CategoryTheory.Langlands

variable (Q : Vault D L)
variable {m n d : Machine L.P} {A B : Shape}
variable {E : Clear U R}

abbrev hold (m : Machine L.P) (E : Clear U R) := Q.H.ship m ⊗ₒ E
abbrev board (m : Machine L.P) (E : Clear U R) : Mor (Q.hold m E) (m.amb ⊗ₒ E) :=
  Q.H.dock m ▷ₐ E

def radiate (m : Machine L.P) (p : Q.H.Pulse A) (f : A.pos ↪ m.A.pos) :
    Nozzle D (Q.H.ship m) :=
  ⟨fun i => Q.H.cost p i + L.cost m (Q.H.column p) f, Q.H.echo p m f⟩

def broadcast (m : Machine L.P) (E : Clear U R) (p : Q.H.Pulse A) (f : A.pos ↪ m.A.pos) :
    Nozzle D (Q.hold m E) :=
  (Q.radiate m p f).tensor (.idle D E)

@[instance_reducible]
def voice : Voice L where
  Air := Q.H.Pulse
  col := Q.H.column
  live := Q.H.live
  bid m _ p f E t J :=
    buy (Q.broadcast m E p f) t (J.refMap (Q.board m E).pull) / L.S.total m

theorem len_ship (m : Machine L.P) : len _ (Q.H.ship m) = L.S.total m := by
  rw [← Sb.rk_top, Scene.total, ← Q.sound.range, ← Mor.push_top]
  exact ((len _).sb_push_monic (Q.sound.monic m) _).symm

theorem board_monic (m : Machine L.P) (E) : (Q.board m E).Monic :=
  (tRight_exact E).map_monic (Q.sound.monic m)

theorem board_range (m : Machine L.P) (E) :
    (Q.board m E).range = (L.S.rel m).tensor ⊤ := by
  rw [Sb.tensor_top, ← Q.sound.range]
  exact ((tRight_exact E).sub_range _).symm

theorem put_back {s : Sb (m.amb ⊗ₒ E)} (h : L.Scope m s) :
    (Q.board m E).push ((Q.board m E).pull s) = s := by
  rw [Mor.push_pull, Q.board_range]
  exact inf_eq_left.mpr h

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Ration
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

/-!
# Fold the laminate; relay vertical steps on xp rays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

abbrev loom := Woof.sigma P.J (fun _ => U)
abbrev warp := P.torch.decree P.V F P.a P.recs
abbrev lamp := P.torch.office F P.a P.recs
abbrev rows (j) := (P.D j).layer

namespace Fits

variable {P} (h : P.Fits b n)
include h

theorem fold [Serre.Available.{0}] [DepositLaw] :
    Laminate P.J (m.station U F) P.k P.υ P.a P.A P.ε where
  limit := h.limit
  nonneg := h.nonneg
  lock := h.lock
  low := h.low
  continuous := h.w.choose_spec.lit.pledge.quotes
  pos := h.pos
  wide := h.wider
  base := h.w.choose_spec.aboard.toFoundation
  pad := rfl
  face := h.face
  horizontal := h.w.choose_spec.lit.pledge.rates
  vertical j := (h.aim j).rates (h.fits j).served.keystone.regular.toRates

theorem fee_live (i) : (P.fee i).Live F P.a :=
  fan_live h.unary h.pos i

theorem rate_live (i j) :
    (P.Q j).ledger.live (P.fee i).width (P.ρ j (P.fee i).yaw) :=
  (h.aim j).live ((h.fee_live i).larger h.wider.le)

theorem echo [Serre.Available.{0}] [Service] [DepositLaw] [PivotLaw] (i : P.Ray) :
    P.loom.Relays P.warp.st (P.fee i).pace P.lamp.duo P.warp.head
      (fun j => along F P.A (P.υ j)) (fun _ => head F P.A) :=
  XP.relay h.fold h.large.life.peer rfl (h.fee_live i)

end Fits

abbrev runup (j i) := rate (I := I) (P.fee i).width (P.ρ j (P.fee i).yaw)

lemma runup_eq (j i q) : P.runup j i q =
    ⟨q • (P.fee i).width,fun _ => q • (P.fee i).width,P.ρ j (q * (P.fee i).yaw)⟩ := by
  simp only [runup, rate, ρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]

lemma runup_lab (j i) :
    (P.rows j).head.lab (P.runup j i 1) = (P.stencil j).dir i := by
  rw [runup_eq,one_smul,one_mul]
  rfl

lemma warp_lab (i) : P.warp.head.lab ((P.fee i).pace (I := Course.Year I) 1) = P.sweep.dir i :=
  Fee.lab _

namespace Fits

variable {P} (h : P.Fits b n)

/-- Capital on each vertical. -/
abbrev reel (j) : Teller.Reel (x.machine m) (P.Q j).Yaw :=
  (h.fits j).capital.choose

abbrev asRow (j i) :=
  (h.reel j).forge (F.light n) (P.fee i).width (P.ρ j (P.fee i).yaw)

/-- Annual valuation: the width chips are printed and priced in row mode. -/
@[instance_reducible]
def forge (i : P.Ray) : Forge (Course.machine (x.machine m)) where
  n := F.light n
  x := (P.fee i).width
  allow v := (h.asRow v.1 i).allow v.2

lemma retake (i j) : P.loom.forge (h.forge i) j = h.asRow j i := rfl

lemma axis (i) : (h.forge i).Axis P.warp.st (P.fee i).pace := by
  have w := (h.fee_live i).white
  exact ⟨w.nonneg,w.supports,one_smul _ _,funext fun _ => one_smul ..⟩

lemma reliable (j i) :
    (h.reel j).Reliable (P.D j).award (P.rows j).st
      (P.fee i).width (P.ρ j (P.fee i).yaw) :=
  ((h.fits j).capital.choose_spec _ _ (h.rate_live i j)).1

lemma stocks (i j) :
    (P.loom.forge (h.forge i) j).Stocks (P.rows j).st (P.rows j).guard := by
  have : (m.station U F).U.CI := (h.fits j).ci
  exact ((h.fits j).capital.choose_spec _ _ (h.rate_live i j)).2.stocks _

lemma backs (i j) :
    (P.loom.forge (h.forge i) j).Backs (P.runup j i) (P.rows j) := by
  have : U.CI := (h.fits j).ci
  obtain ⟨k,hk⟩ := UFrame.CI.exists_tendsto U
  exact ((h.fits j).toPosted.bright (w := x.wharf m U F) (h.rate_live i j)
    (h.reliable j i) (h.fits j).dim.le).backs hk

end Fits

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

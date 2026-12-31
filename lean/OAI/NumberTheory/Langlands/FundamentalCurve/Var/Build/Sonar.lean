module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Pulse.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Bid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Audit


/-!
# Screen expression for a bid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A : Shape}

namespace Bid.Win
variable {b : Bid T A} (w : b.Win)
variable (m : Machine (palette T)) (f : A.pos ↪ m.A.pos)

open Ctx Emb Board
variable (i : Tick)

abbrev addon : Loom (palette T) m.A := .leaf (w.pin.plug f)
abbrev site := flat m w.board
abbrev task := play (m.take (w.addon m f))

lemma site_safe :
    ∀ᶠ i in later, Disjoint ((w.site m).paper.tick i).pay.ker
      ((w.site m).raw (w.task m f) i) := by
  unfold task
  rw [play_wall]
  have g : (w.site m).Good (base (m.take (w.addon m f))).plan := flat_good m (w.addon m f)
  exact ((base (m.take (w.addon m f))).shelter g).safe

lemma facing :
    ((deck m).pair w.board).raw (bar (w.addon m f) (Sum.inl ∘ Sum.inl) Sum.inr) i =
      (T.d i).screen (b.w i) _ (b.pulse.ping m f i) := by
  apply eq_of_forall_le_iff
  intro X
  rw [bar,curtain_unit,pins,Chip.arm_place]
  rw [Pulse.ping,Pulse.screen_listen _ _ _ ((deck m).paper.tick i).clear (b.chip.pos i)]
  simp only [Chip.arm, raw, Rule.run_infs, Finset.le_inf_iff, Finset.mem_univ,forall_true_left,
    Rule.le_run_cable]
  constructor
  · intro h j k hk; exact h j 0 Nat.one_pos k hk
  · intro h j _ _ k hk; exact h j k hk

end Bid.Win

abbrev vesselSpace (m : Machine (palette T)) (i : Tick) : Ctx R.Bundle :=
  .leaf (R.ofN ((vessel m).ship.rep i))

def Bid.signal (b : Bid T A) (m : Machine (palette T)) (f : A.pos ↪ m.A.pos) (i) :=
  (T.d i).screen (b.w i) (vesselSpace m i) (b.pulse.echo m f i)

namespace Bid.Win
variable {b : Bid T A} (w : b.Win)
variable (m : Machine (palette T)) (f : A.pos ↪ m.A.pos)

open Ctx Emb Board

lemma image (i) :
    ((vessel m).inc i ▷ₐ (b.cell i).space.gen).push (b.signal m f i) =
      (w.site m).raw (w.task m f) i := by
  refine ((T.d i).restrict_screen Ready.valid (b.chip.pos i).le (x := vesselSpace m i)
    (fun _ ↦ R.neutral_ofN _) _ ((vessel m).int _) _ (b.pulse.core_ping m f i)).trans ?_
  have inc : ((vessel m).inc i).range = (deck m).raw (play m) i :=
    congrFun (load m) i
  rw [inc]
  change _ = ((deck m).pair w.board).raw
    ((play (m.take (w.addon m f))).relabel (Equiv.sumAssoc ..).symm) i
  rw [take_play m (w.addon m f), ← w.facing m f i, inf_comm]
  rw [raw,Rule.natural]
  rfl

private lemma route_eq (i) :
    (vessel m).send i ⊗ₐ w.pay i =
      ((vessel m).inc i ▷ₐ (b.cell i).space.gen) ≫ₐ ((w.site m).paper.tick i).pay := by
  simpa only [Hull.send, Mor.aid_seq] using!
    tMap_seq ((vessel m).inc i) ((deck m).paper.tick i).pay (aid _) (w.pay i)

lemma audit :
    Audit (fun i ↦ (vessel m).send i ⊗ₐ w.pay i) (b.signal m f)
      ((scene T).link m (w.addon m f)) := by
  have k : (scene T).link m (w.addon m f) = (w.site m).eval (w.task m f) :=
    flat_link ..
  rw [k]
  constructor
  · refine Track.congr_all ((w.site m).shows _) fun i ↦ ?_
    rw [route_eq,Mor.seq_push,w.image]
  · filter_upwards [w.site_safe m f] with i h
    rw [route_eq]
    refine (ExactSize.monic (((vessel m).mono i).tensor (IsoA.refl _).hom_monic) _).seq ?_
    rw [ExactSize.iff,IsoA.refl_hom,w.image]
    exact h.symm

end Bid.Win
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

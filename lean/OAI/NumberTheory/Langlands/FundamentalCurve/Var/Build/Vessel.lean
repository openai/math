module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Fleet


/-!
# Per-machine vessels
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
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

lemma safe : ∀ᶠ i in later, Disjoint ((deck m).paper.tick i).pay.ker ((deck m).raw (play m) i) := by
  rw [play_wall]
  exact ((base m).shelter (deck_good m)).safe

def vessel := (Hull.launch ((deck m).raw_clear _) (safe m)).choose

lemma load : (vessel m).load = (deck m).raw (play m) :=
  (Hull.launch ((deck m).raw_clear _) (safe m)).choose_spec

lemma range :
    (vessel m).dock.range = (scene T).rel m :=
  (vessel m).shows.eq ((deck m).shows _) (fun _ ↦ by rw [load])

lemma sends : ∀ᶠ i in later, ((vessel m).send i).Monic := by
  filter_upwards [safe m] with i h
  rw [← load] at h
  exact seq_monic ((vessel m).mono i) h

lemma monic : (vessel m).dock.Monic := (vessel m).monic (sends m)

open Ctx Emb
local notation "empty" => Machine.empty (palette T) Shape.one

lemma bind_unit :
    ∃ l : ∀ i, IsoA (tUnit R.N) ((vessel empty).ship.rep i),
      ((plan R clock).iso (tUnit _) (vessel empty).ship l).hom ≫ₐ (vessel empty).dock =
        (tRUnit _).inv := by
  have e := (Print.Route.runit (Print.unit (U := clock) (R := R))).symm
  obtain ⟨l,h,_⟩ := Hull.unit.match_route (vessel empty) e (fun i ↦ by
    rw [Hull.load_unit, insertA_top,load,empty_play]; rfl)
  exact ⟨l,h.symm.trans (Mor.aid_seq _)⟩

abbrev flotilla := (vessel m).pair (vessel n)

abbrev whole := (deck m).pair (deck n)

structure Link where
  e i : Iso ((whole m n).paper.src i) ((deck (m.pair n)).paper.src i)
  l i : IsoA ((flotilla m n).ship.rep i) ((vessel (m.pair n)).ship.rep i)
  rows i j : ((whole m n).row i j).map (e i).emb =
    (deck (m.pair n)).row i (Board.through j)
  comm : (flotilla m n).dock ≫ₐ (m.onPair n).hom =
    ((plan R clock).iso _ _ l).hom ≫ₐ (vessel (m.pair n)).dock
  load i s : (R.nGen.map (l i).hom).push (((flotilla m n).inc i).pull s) =
    ((vessel (m.pair n)).inc i).pull (cyl[(e i).emb] s)

private lemma pair_load :
    (flotilla m n).load = (whole m n).raw
      ((play m).relabel Sum.inl ⊓ (play n).relabel Sum.inr) := by
  funext i
  rw [flotilla,Hull.load_pair,load,load]
  simp only [Board.raw, Rule.natural]
  rfl

lemma bind_pair : Nonempty (Link m n) := by
  obtain ⟨e,r,k⟩ := pair_move m n
  obtain ⟨l,h,g⟩ := (flotilla m n).match_route (vessel (m.pair n)) r (fun i ↦ by
    rw [pair_load,load,← pair_play]
    simp only [Board.raw, Rule.natural,k]
    rfl)
  exact ⟨⟨e,l,k,h,g⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

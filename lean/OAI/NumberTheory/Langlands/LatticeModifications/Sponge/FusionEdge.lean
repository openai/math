module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-!
# Transport along tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {X Y X' Y' : Batch M.N} {a b : ℝ}

theorem hit_wr (p : Lamps M) (f : Tape M X X') (Y) (i) :
    (fusion M X Y).hit p i ≫ₐ (f.wr Y).map p i =
    (p i).eye.active.wr (f.map p i) _ ≫ₐ (fusion M X' Y).hit p i := by
  have h := congrArg (p i).eye.map (M.mult_wr i (f.val i) (Y i)).symm
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, Bench.Eye.map_wr] at h
  exact h

theorem hit_wl (p : Lamps M) (f : Tape M Y Y') (X) (i) :
    (fusion M X Y).hit p i ≫ₐ (f.wl X).map p i =
    (p i).eye.active.wl _ (f.map p i) ≫ₐ (fusion M X Y').hit p i := by
  have h := congrArg (p i).eye.map (M.mult_wl i (X i) (f.val i)).symm
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, Bench.Eye.map_wl] at h
  exact h

variable {U : UFrame I} [Serre.Available.{0}]

theorem isX_tape (f : Tape M X X') (Y) (h : (mealMap U p f).IsIso) :
    IsX U p (fusion M X Y) (fusion M X' Y) (mealMap U p (f.wr Y)) :=
  ⟨f.map p, (f.wr Y).map p, h, rfl, Eventually.of_forall (hit_wr p f Y)⟩


theorem isY_tape (f : Tape M Y Y') (X) {r} (h : f.Uses U r) :
    IsY U p (fusion M X Y) (fusion M X Y') r (mealMap U p (f.wl X)) :=
  ⟨f.map p, (f.wl X).map p, rfl, h.fire.mono fun i hi =>
    ⟨(p i).eye.supports_map hi, hit_wl p f X i⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge

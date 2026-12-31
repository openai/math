module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mooring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rooted.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Fathom

/-! # Buoying polygon endpoints from rooted prices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open uAtlas

-- `hm` to cross definitional equalities *before* taking pullbacks:
-- avoids costly reductions of structure projections in the kernel.
private lemma fundWind (c : S.Center) {l : ℕ} (r : S.Rooted l) (h : S.Fits 1 l)
    (z : R.E) {t : (uAtlas R.p R.k R.σ (S.profile c.i).word 1) ⟶ lat R.p R.k R.n}
    (s : VertexSeat t z (lat.universal R.p R.k R.n))
    (M : EQC (S.turnAct 1 c.i).gd)
    (hm : M = seatWind (S.room 1 c.i) s) :
    ((EQC.pull (c.castOff h)).obj M).Funds R.p (rigCost h S.principal) (1/2) := by
  rw [show c.castOff h = Stile.pathMap h c.i from rfl, hm]
  obtain ⟨j,⟨e⟩⟩ := Fathom.vertexPay h c.i z s
  exact (r.principalVertex h.le c.i j z).iso e

private lemma bundlePull {k : Type} [CommRing k] {X Y : Space k}
    {G : GD X} {H : GD Y} (M : EQC.Bund H) {f} (α : G.Map H f) :
    (M.pull α).obj = (EQC.pull α).obj M.obj := rfl

lemma buoying (a : ArborLaw) (c : S.Center) :
    ∃ n, ∀ {l : ℕ}, n ≤ l → ∀ (h : S.Fits 1 l), c.Mooring h := by
  obtain ⟨n,q⟩ := Filter.eventually_atTop.1 (a S)
  refine ⟨n,fun {l} hl h => ?_⟩
  have r := q l hl
  refine ⟨fun {_} hx => GD.positive_weak (r.positive h.le hx), ?_, ?_⟩
  · intro b
    unfold west
    rw [bundlePull]
    exact fundWind c r h _ (seatWest R.p R.k R.σ b.val)
      (packWest R.p R.k R.σ (S.room 1 c.i) b.val).obj rfl
  · intro b
    exact fundWind c r h _ (seatArc R.p R.k R.σ b.val 0)
      (eastWind R.p R.k R.σ (S.room 1 c.i) b.val) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

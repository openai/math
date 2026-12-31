module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralRelPicClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Exponent
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.WeakCone

import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Margin.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Calm.Still
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Tower.IncTower
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure
import OAI.NumberTheory.Langlands.AG.RedCore

/-! # Exact-power Hasse invariant -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space Hasse _root_.CategoryTheory Lens

variable {p n : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  [IsAlgClosed k] {X : Space k} {G : GD X} {s : GhostSystem p G n}

/-- Integral relative determinant unconditional. -/
theorem tariff (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    [IsAlgClosed k] : Nonempty (IntegralRelPic p k) := by
  have := integralRelPicAPI p k
  exact IntegralRelPicAPI.nonempty

/-- Exact exponent. Here X is the object atlas, G the equivariance,
s ambient isogeny-module descent data with lattice M,
F presents Frobenius on objects by giving the backwards map,
P represents det(M : F⁺M), F⁺ denoting the positive action.

On the whole stage discarding strictly higher signatures, which
includes the closure of the signature stratum, there is an invariant
section of the prescribed power cutting out that signature by
nonvanishing. -/
theorem invariant [PerfectLocal p X] [PerfectLocal p G.arr]
    (T : IntegralRelPic p k)
    {D b u : ℕ} (hn : 0 < n)
    (F : Lens p X n) (M : s.Lat) (bd : F.Bounded M u)
    (h : F.Calm M D)
    (margin : F.Margin M D b) (budget : 2*b < p^D) :
    (∀ t, ∃! σ : Sig b n, t ∈ F.locus M D σ) ∧
    (∀ S : Set (Sig b n), IsLowerSet S → IsClosed (⋃ σ ∈ S, F.locus M D σ)) ∧
    ∀ σ : Sig b n,
      let L := F.locus M D σ
      let Z := F.stage M D σ
      G.Stable L ∧ G.Stable Z ∧ IsClosed Z ∧ closure L ⊆ Z ∧
      ∀ P : ELine G, P.cls = T.get M (Lens.image h) →
        let i := (X.red Z).ι
        let Q := (P.pow ↑(2 * exponent (p^D) n : ℕ)).pull (G.restrictMap i)
        ∃ z : Q.sheaf.val.Sec, Q.sheaf.InvariantSec z ∧ z.nonvanishing = ptMap i ⁻¹' L := by
  have := flagAPI
  refine ⟨margin.partition, fun _ => margin.closed, ?_⟩
  intro σ L Z
  refine ⟨margin.stable h _, margin.stage_stable _ h, margin.stage_closed _, margin.stage_closure _, ?_⟩
  intro P e i Q
  have := integralRelPicAPI p k
  have := AG.Grass.api
  have := properDescent k
  have : PerfectLocal p (X.red Z).space := PerfectLocal.red p (margin.stage_closed _)
  let v := G.restrictMap i
  have r := Lens.near h bd
  have op := margin.stage_open σ i (range_red Z).subset
  unfold L
  rw [← margin.locus_pull v σ] at op ⊢
  exact (h.pull v).still T Hasse.Action.Tower.modelAPI (r.pull v) (margin.pull v)
    hn budget op Q (multiple T r (by rw [ELine.cls_pow, e, natCast_zsmul]) v)

end OAI.NumberTheory.Langlands.LatticeModifications.Meed

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Insert

/-!
# Range objects for the wake of a Y cut

The cut read at X gives generators for the wake in every observation.
Hence to realize the wake in Y it suffices to check its test exactness.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {x : Hall S} {y : Hall S}
  {Ω : M} [LengthComplete y.coeff]
  {b : Booth y}

section
variable {d : Deal y x M}
/-- A positive image for the Y test against j. -/
structure Floe (R : Roster d Ω) (c : Cut b) (j : x.ix) where
  obj : y.cat.ac
  arrow : Mor obj (R.tgt j)
  mono : (ice b).Mono arrow
  image (l) : (((ice b).eval l).map arrow).range = R.wake (b.idx l) j (c.pad l _)

def Roster.bare (R : Roster d Ω) (b : Booth y) (j : x.ix) :
    Floe R (fun _ : b.Label => ⊤) j where
  obj := R.tgt j
  arrow := aid _
  mono := ⟨R.pos _ _, R.pos _ _, fun l => by rw [AF.map_aid]; exact (Mor.IsIso.aid _).monic⟩
  image l := by simp [Cut.pad, R.wake_top]; rfl

variable {R : Roster d Ω} {c : Cut b} {j : x.ix} (F : Floe R c j)

theorem Floe.lift (hb : b.Good) {Z : y.cat.ac} (pz : (ice b).Pos Z) (t : Mor Z (R.tgt j))
    (ht : ∀ l, (((ice b).eval l).map t).range ≤ R.wake (b.idx l) j (c.pad l _)) :
    ∃ s : Mor Z F.obj, s ≫ₐ F.arrow = t :=
  hb.projects.good.lift pz F.mono t (fun l => (ht l).trans_eq (F.image l).symm)
end

variable {ι : Type} {g : Game x y M ι} (R : Roster g.d Ω)

theorem Floe.mass {R : Roster g.d Ω} {c : Cut b} {j : x.ix} (F : Floe R c j) :
    mass b F.obj = bill g Ω c j b.shape.box := by
  rw [bill, cost, R.cost, ← F.image]
  exact ((len _).rk_monic (F.mono.monic _)).symm

theorem Roster.floe {t : ℝ} (tic : Ticket g b t) {c : Cut b} {j : x.ix}
    {Z} {m : Mor Z (y.w (x.wire j))} (e : encloses c (x.wire j) m)
    (test : yTest g Ω c j) : Nonempty (Floe R c j) := by
  let f (a) := m ≫ₐ R.arrow j a
  let W (l) := R.wake (b.idx l) j (c.pad l _)
  have eq (l) : W l = ⨆ a, (((ice b).eval l).map (f a)).range :=
    iSup_congr fun a => (encloses_image e l _).symm
  refine (tic.welcomes f W (R.pos j b) (fun _ => e.1.source) ?_ ?_).elim
      (fun X ⟨g,q,h⟩ => ⟨X,g,q,h⟩)
  · intro l
    rw [eq]
    exact isLUB_iSup
  · intro s
    apply Saturates.exactOn
    · refine (test s).congr (fun k => R.cost ..) ?_
      exact fun k => (R.cost ..).trans (congrArg rk ((R.y_matches tic.good j s k).push _).symm)
    · exact fun k => (((ice_good tic).tests (R.pos j b) s).exact k).seq_eq_zero
    · intro k
      rw [eq, eq, ((ice b).edge (R.tgt j) s k).gc.l_iSup]
      refine iSup_mono fun a => ?_
      rw [← Mor.range_seq, Grid.edge_natural]
      exact Mor.range_seq_le ..

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

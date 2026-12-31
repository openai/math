module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.BoardGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Facet
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Brook
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.BeltHeart

/-! # Realization facet tickets -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac
variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}

open Obstruction

variable {C M : Ac.{0}} [Abel C] [Abel M] [Tensor C] {A : Auditorium C M}
variable {I : Type}


abbrev Route.reed (R : Route) := brook (R.Q 0) R.f

namespace Spin

variable (b : Spin h) (d : Duet P.duo A) (u : (I → Bool) → h.Index)

@[instance_reducible]
def roller (σ : h.Index) : AF R.D M := (b.on σ).seq d.pair

lemma roller_exact (σ) : (b.roller d σ).Exact :=
  fun _ _ _ _ _ s => d.pair_exact (b.exact σ s)

lemma amount (σ X) : A.m (b.roller d σ X) = R.reed.r X :=
  (d.pair_rank _).trans (b.rank σ X)

lemma scales (σ) : R.reed.toBelt.Scales A.b (b.roller d σ) 1 := by
  have l := b.disp σ
  have h : R.reed.toBelt.Scales R.reed.toBelt (b.on σ) 1 :=
    (R.Q 0).belt_scales _ _ _ _
      (fun X => by simp; exact l.charge X.1)
      (fun X => by rw [one_mul]; exact (l.mass X.1).le)
      (fun _ _ => l.ge_iff.mpr)
      (fun _ _ => l.low_iff.mpr)
  have w := d.pair_scales
  change R.reed.toBelt.Scales _ _ _ at w
  refine ⟨?_, ?_,fun s => w.hi (h.hi s), fun s => w.lo (h.lo s)⟩
  · exact fun X => (w.deg _).trans (by rw [h.deg]; simp)
  · exact fun X => (w.mass_le _).trans (by rw [one_mul]; exact h.mass_le X)

@[instance_reducible]
def facet : Facet A R.reed I where
  roll ξ := b.roller d (u ξ)
  exact _ := b.roller_exact d _
  rank _ X := b.amount d _ X
  scales _ := b.scales d _

variable {E : R.LastEdge} (F : Film E P h) (U : Coals₀ (R.X 1))

@[instance_reducible]
def pair (t : (R.Q 0).Ioc R.f (R.f+1) (E.L.obj U.val)) :
    (b.facet d u).Pair (R.H (E.L.obj U.val)) where
  left ξ := d.left (F.A (u ξ) U)
  right := d.right F.B
  u ξ := ((d.iso.app _ _).trans (d.pair.iso (F.cast b (u ξ) U t))).symm

end Spin
end OAI.NumberTheory.Langlands.LatticeModifications.Replay

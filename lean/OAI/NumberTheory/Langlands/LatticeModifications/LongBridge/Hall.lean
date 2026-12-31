module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Cost

import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! A split hall for countably many objects of the fog. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter

variable [Serre.Available.{0}] {I : Type} (g : Fog I)

lemma hall [g.U.CI] {n} (X : ℕ → g.world) (hx : ∀ k, Out g.τ n (X k)) :
    ∃ H : g.world, Out g.τ n H ∧
    ∃ (a : ∀ k, Mor (X k) H) (b : ∀ k, Mor H (X k)),
      (∀ k, a k ≫ₐ b k = aid _) ∧ (∀ k l, k ≠ l → a k ≫ₐ b l = 0) := by
  obtain ⟨r,hr⟩ := UFrame.CI.exists_tendsto (U := g.U)
  let x k := g.repr (X k)
  let y i (j : Fin (r i)) := x j i
  let z i := bipro (y i)
  let Z := g.fuse.obj z
  let u k i : Mor (x k i) (z i) :=
    if h : k < r i then bipro.incl (y i) ⟨k,h⟩ else 0
  let v k i : Mor (z i) (x k i) :=
    if h : k < r i then bipro.proj (y i) ⟨k,h⟩ else 0
  let A := (beat g.τ n Z).range
  have h k : A ≤ (g.fuse.map (v k)).ker := by
    rw [Mor.range_le_ker_iff, Pulse.natural]
    change _ ≫ₐ beat g.τ n (X k) = 0
    rw [hx k, Mor.seq_zero]
  refine ⟨A.quot, out_quot .., fun k => g.fuse.map (u k) ≫ₐ A.proj,
    fun k => A.desc _ (h k), ?_, ?_⟩
  · intro k
    erw [Mor.seq_assoc, Sb.proj_desc, ← g.fuse.map_seq]
    change _ = aid (g.fuse.obj (x k))
    erw [← g.fuse.map_aid]
    apply g.map_congr
    filter_upwards [hr.eventually (eventually_gt_atTop k)] with i hi
    dsimp only [u,v]
    rw [dite_eq_left hi, dite_eq_left hi]
    exact bipro.incl_proj _ _
  · intro k l hkl
    erw [Mor.seq_assoc, Sb.proj_desc, ← g.fuse.map_seq]
    apply g.map_eq_zero
    filter_upwards [hr.eventually (eventually_gt_atTop k),
      hr.eventually (eventually_gt_atTop l)] with i hi hj
    dsimp only [u,v]
    rw [dite_eq_left hi, dite_eq_left hj]
    exact bipro.incl_proj_ne (y i) (fun e => hkl (congrArg Fin.val e))

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

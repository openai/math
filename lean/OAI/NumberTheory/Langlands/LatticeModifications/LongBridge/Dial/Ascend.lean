module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Flat
public import OAI.NumberTheory.Langlands.AbelClimb

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Cocone
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.SkyCost
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! The climb property for each fixed depth. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

open scoped Topology

lemma ofReal_rk {X Y : d.D} (f : Mor X Y) :
    ENNReal.ofReal ((len _).rk f) = fee g (d.ι.map f).range.obj :=
  (d.ofReal_len f.range.obj).trans
    (fee_iso _ (range_comparison d.exact f).some)

lemma climb [g.U.CI] (hd : d.Valid) (t : ℝ) :
    Climb (len d.D) (fun X => tau t X = 0) := by
  intro r X hx hle f self comp thick
  obtain ⟨n,hn⟩ := hd.exists_mul t
  have ho i : Out g.τ n (d.ι (X i)) := by
    have hl := d.slab_mono hn (d.ι (X i))
    unfold slab at hl
    rw [← d.incl_tau t, hx, d.ι.map_zero, Mor.range_zero] at hl
    rw [Out, hd.beat_eq]
    refine Mor.ext fun x => ?_
    rw [Mor.zero_apply]
    exact hl (show d.τ _ _ x ∈ _ from ⟨x,rfl⟩)
  let F i j := d.ι.map (if h : i ≤ j then f h else 0)
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hv : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Y,q,o,hq,hy,hqr⟩ := cocone g _ ho F
    (by intro; simp [F, self])
    (by intro i j k h k'; simp [F,h,k',h.trans k',← AF.map_seq,comp]) V hv
  have b : fee g Y ≤ ENNReal.ofReal r := le_of_tendsto hy (Eventually.of_forall fun j => by
    rw [← d.ofReal_len]
    exact ENNReal.ofReal_le_ofReal (hle j))
  have fin : g.Finite Y := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ν_le_fee _ _).trans b)
  let Z : d.D := ⟨Y,fin,n,o⟩
  let p i : Mor (X i) Z := d.stock.liftMor (q i)
  have hp : ∀ ε > 0, ∃ i, r - ε ≤ (len d.D).rk (p i) := by
    intro ε hε
    obtain ⟨i,hi⟩ := thick ε hε
    use i
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (len d.D).rk (p i) from
      (len _).nonneg _)).mp
    rw [d.ofReal_rk]
    change _ ≤ fee g (q i).range.obj
    apply ge_of_tendsto (hqr i)
    filter_upwards [hv (eventually_ge_atTop i)] with j hij
    dsimp only [F]
    rw [dite_eq_left hij, ← d.ofReal_rk]
    exact ENNReal.ofReal_le_ofReal (hi i le_rfl j hij)
  refine ⟨Z,p,?_,?_,hp⟩
  · have hr := ((len d.D).nonneg _).trans (hle 0)
    have hz := (ENNReal.ofReal_le_ofReal_iff hr).mp ((d.ofReal_len Z).le.trans b)
    apply le_antisymm hz
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨i,hi⟩ := hp ε hε
    exact sub_le_iff_le_add.mp (hi.trans ((len _).rk_le_tgt _))
  · intro i j h
    have h' := hq i j h
    dsimp only [F] at h'
    rw [dite_eq_left h] at h'
    exact h'

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Manifest

/-!
# Paying prices with a common density
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

private lemma error {D : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {x : Qty} {m : I → Marker} {a : Sheet M.N D} {r : Receipts M a.box}
    (st : Marked s m a) (v : Reckoning s p x r)
    {R S : Plate p} {d}
    (f : ∀ A n, OrdMark s x A n → Tendsto (plateQuote s R S A n) s.U.f (𝓝 d)) :
    Tendsto (fun i => feeQuote R S r i - d * (weight M a.box i * s.unit m i)) s.U.f (𝓝 0) := by
  obtain ⟨z,hz⟩ := st.hasMass
  unfold HasMass at hz
  let g : Stamping a.box := fun i _ => m i
  have good : Stamping.Valid s g := st.badge.mono fun _ t j => ⟨t.1 _,t.2.1.1,t.2.2⟩
  have lim : Tendsto (Stamping.mass s g) s.U.f (𝓝 z) := by
    apply hz.congr'
    filter_upwards with i
    unfold weight
    rw [Finset.sum_mul]
    rfl
  simpa only [sub_self] using (v.rate f good lim).sub (hz.const_mul d)

variable [Serre.Available.{0}]

namespace Spine

variable {P} (t : Spine P)
variable {t} (c : Cell t)

namespace Cell

abbrev load (i : Course.Year I) :=
  weight (Course.machine (x.machine m)) c.box i * P.warp.st.unit t.cells.stamp.mark i

abbrev cost (R S : ℕ → Plate P.sails) (i : Course.Year I) :=
  (P.lamp.lamp i).ν ((c.cut R i).defect (c.cut S i))

end Cell

namespace Pilot

variable {h : P.Fits b n} (H : t.Pilot h)
include H

lemma tonnage : ∃ z, 0 ≤ z ∧ Tendsto c.load P.V.f (𝓝 z) := by
  obtain ⟨z,hz⟩ := (H.flat.loaded.marked (P.quorum.obj c.v) c.u).hasMass
  exact ⟨z, ge_of_tendsto hz (.of_forall fun i =>
    mul_nonneg (weight_nonneg ..) (P.warp.st.unit_pos ..).le), hz⟩

variable {c}

lemma pricing (k : c.On) {z : ℝ} (hz : Tendsto c.load P.V.f (𝓝 z))
    {R S : ℕ → Plate P.sails}
    {g : ℕ → ℝ} {d} (lim : Tendsto g P.J.f (𝓝 d))
    (f : ∀ᶠ j in P.J.f, ∀ A n, OrdMark P.port c.w A n →
      Tendsto (plateQuote P.port (R j) (S j) A n) U.f (𝓝 (g j))) :
    Tendsto (c.cost R S) P.V.f (𝓝 (d*z)) := by
  have e : Tendsto (fun i => c.cost R S i - g i.1 * c.load i) P.V.f (𝓝 0) := by
    apply P.calm
    filter_upwards [f,H.totals k,H.row] with j a v r
    exact error (r.loaded.marked (P.pin j 0 c.v) c.u) v a
  simpa only [sub_add_cancel,zero_add] using e.add ((P.tidal lim).mul hz)

end Pilot
end Spine

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

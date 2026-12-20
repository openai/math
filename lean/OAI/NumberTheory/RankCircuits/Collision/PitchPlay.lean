/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Glint
public import OAI.NumberTheory.RankCircuits.Collision.SpinPlay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Por Assembly Window MeasureTheory Velo

def Phrase.power (P : Phrase) (G : Scale) (i : lane) (x : ℝ) : ℝ :=
  (∫ t, P.tone i x t ^ 2 ∂gauss) + P.amp^2 * square G

@[fun_prop] lemma Phrase.continuous_tone (P : Phrase) (i x) : Continuous (P.tone i x) :=
  P.q.continuous_paint ..

section

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

structure Reading (S : Slope V) (c : Car V)
    (P : Phrase) (i : lane) (x : ℝ) (u : Label) (X : V.Flag) : Prop where
  silent : S.Silent c
  dist : MeasurePreserving u c.law gauss
  glint : S.Glint c (fun z => P.tone i x (u z)) P.amp X

namespace Reading

variable {S : Slope V} {c : Car V} {P : Phrase} {i : lane} {x : ℝ} {u : Label} {X Y : V.Flag}
variable (h : Reading S c P i x u X)
include h

lemma mean : (∫ z, P.tone i x (u z) ∂c.law) = 0 := by
  rw [int_map h.dist _ (by fun_prop)]
  exact P.q.paint_zero ..

lemma ntr (y : c.Seen 0 Y) : X.ntr =ₐ[2] Y.ntr := by
  have t := h.glint.ntr (S.base c y)
  simp only [Pi.zero_apply, sub_zero, h.mean] at t
  trop only [(t.eq .zero).mp rfl]

lemma power (y : c.Seen 0 Y) : HasSt (Y.nd X^2) (P.power G i x) := by
  have t := h.glint.nd_sq (S.base c y) h.silent
  simp only [Pi.zero_apply, sub_zero, int_map h.dist (fun t => P.tone i x t ^ 2) (by fun_prop)] at t
  rw [Y.nd_comm]
  exact t

end Reading
end

namespace Compass
open Freeze

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)
variable {s : Slot} (h : Sector ξ ε s)

lemma fst_gauss : MeasurePreserving Prod.fst (R.car h).law gauss := by
  rw [car,R.table.cold.law, coldLaw]
  exact ⟨measurable_fst, (Measure.map_map measurable_fst (by fun_prop)).trans Measure.map_id⟩

lemma coldRead (P : Phrase) {x} (p : Pitch s.a x) (i : lane) :
    Reading (R.slopeX h) (R.car h) P i x Prod.fst (R.vote P s (iconst _ i)) :=
  ⟨R.silentX h,R.fst_gauss h,(R.slopeX h).glint _ (R.spin_seen h P p i) P.amp_nn⟩

end Compass
end OAI.NumberTheory.RankCircuits.Collision

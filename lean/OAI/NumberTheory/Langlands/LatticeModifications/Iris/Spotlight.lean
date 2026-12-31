module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint

/-!
# Color at a call sign; allowing for a reservation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Mandate Worth Ministry Supply Custodian

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {Ω : Mask S} {e : Eagle P.s Ω}

variable {I : Type} {M : Machine I} {r : Cab M P}
  {H J : Qty} {u : S.clock.Pigment → ℝ}
  {d : Dealer S} {b : Bid}

lemma white_smul_pos {F : Face} (h : F.White H) {x : ℚ} (hx : 0 < x) :
    F.White (x • H) where
  supports i hi := by rw [Pi.smul_apply,h.supports i hi,smul_zero]
  nonneg i := mul_nonneg hx.le (h.nonneg i)
  positive r hr := (h.positive r hr).imp fun _ p => mul_pos hx p

lemma white_add_union {F G : Face} (h : F.White H) (j : G.White J) :
    (F ∪ G : Face).White (H + J) where
  supports i hi := by
    rw [Pi.add_apply,h.supports i (fun m => hi (Finset.mem_union_left _ m)),
      j.supports i (fun m => hi (Finset.mem_union_right _ m)), add_zero]
  nonneg := add_nonneg h.nonneg j.nonneg
  positive r hr := by
    rw [Face.slots, Finset.image_union, Finset.mem_union] at hr
    rcases hr with m|m
    · exact (h.positive r m).imp fun _ p => add_pos_of_pos_of_nonneg p (j.nonneg _)
    · exact (j.positive r m).imp fun _ p => add_pos_of_nonneg_of_pos (h.nonneg _) p

namespace CallSign
variable (t : CallSign P d b H J u) (k : P.Good)
include t k

lemma bold : S.clock.Bold p P.s.q.shape.order u := by
  rw [← t.here, ← k.stays.x]
  apply ClockData.bold_tint
  · obtain ⟨c,hc⟩ := t.left.positive P.s.x (by rw [k.left]; exact Finset.mem_singleton_self _)
    have m : (P.s.x,c) ∈ P.X := by
      by_contra h
      exact hc.ne' (t.left.supports _ h)
    refine lt_of_le_not_ge (fun _ => Rat.cast_nonneg.mpr (t.left.nonneg _)) ?_
    exact fun h => (Rat.cast_pos.mpr hc).not_ge (h ⟨_,m⟩)
  · intro i _
    have p := k.fits.legal.chamber i (P.left i.property)
    rw [k.slot_x i.property] at p
    exact p

lemma west (r : Cab M P) (e : Eagle P.s Ω) :
    (r.floor e).color false ((wing r.wheel P.s false).here H) = u := by
  rw [r.wing_color k,r.period_paint k]
  exact t.here

lemma east (r : Cab M P) (e : Eagle P.s Ω) :
    (r.floor e).color true ((wing r.wheel P.s true).here J) = u := by
  rw [r.wing_color k,r.period_paint k]
  exact t.there

lemma westWhite (r : Cab M P) : (wing r.wheel P.s false).F.White H := by
  rw [r.side k]
  exact t.left

open Clerk

lemma fund (r : Cab M P)
    (v : e.Valid) (rent : e.rent = P.rent)
    {g} (clear : P.Clear g) {C a δ x : ℚ}
    (hi : 2*g ≤ (C:ℝ) * H P.i) (hj : g ≤ (C:ℝ) * J P.j)
    (ha : 0 < a) (hp : 0 < δ) (eq : δ = C*a) (hx : δ ≤ x)
    (f) (hf : f = 0 ∨ e.P.O.Live (((δ:ℝ)/2) • u) f) :
    Fund (r.floor e) P.feather.paint false f (x • H + δ • J) a := by
  have w : 0 < δ / 2 := half_pos hp
  have p : 0 < (a : ℝ) := Rat.cast_pos.mpr ha
  have h := white_smul_pos t.right hp
  have j : ∀ z : ℚ, δ/2 ≤ z →
      Broad e r.wheel P.feather.paint (z • H + δ • J) a := by
    intro z hz
    have hz' := white_smul_pos t.left (w.trans_le hz)
    refine r.broad k v rent clear (white_add_union hz' h) p ?_ ?_
    · rw [Pi.add_apply, Rat.cast_add]
      refine le_add_of_le_of_nonneg ?_ (Rat.cast_nonneg.mpr (h.nonneg _))
      rw [Pi.smul_apply, smul_eq_mul,Rat.cast_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (Rat.cast_le (K := ℝ) |>.mpr hz) (Rat.cast_nonneg.mpr (t.left.nonneg _)))
      rw [eq]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hi p.le]
    · rw [Pi.add_apply,Rat.cast_add]
      refine le_add_of_nonneg_of_le (Rat.cast_nonneg.mpr (hz'.nonneg _)) ?_
      rw [Pi.smul_apply,smul_eq_mul,eq]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hj p.le]
  rcases hf with rfl|p
  · exact .inl ⟨rfl,j x (by linarith)⟩
  · right
    refine ⟨_,_,?_,j (x-δ/2) (by linarith),white_smul_pos (t.westWhite k r) w,?_⟩
    · rw [sub_smul]
      abel
    · rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul,t.west k]
      push_cast
      exact p

end CallSign
end OAI.NumberTheory.Langlands.LatticeModifications.Iris

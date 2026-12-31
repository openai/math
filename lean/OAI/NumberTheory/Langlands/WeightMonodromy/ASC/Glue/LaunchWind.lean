module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Launch
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Pitch
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Winding under rotation
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}
variable {I : Type} {Q : Palette S K.G I}

variable {u : Plate}

theorem broad (K : Sky) (s : Side) (ok : u.OK) : (u.X K s).thick.mass < u.a := by
  simp only [Plate.X, Profile.mass_slab, max_eq_left ok.age.le]
  exact mul_lt_of_lt_one_left ok.age (max_lt (by linarith [ok.short]) zero_lt_one)

theorem prefix_bar (s : Side) (ok : u.OK) (g : K.G) (t : ℝ) :
    ((u.col s g).head t).thick =
      Profile.bar u.lo u.hi (measurableSet_singleton g) (u.a * min 1 (max 0 t)) := by
  ext z
  rw [Shape.thick_head]
  simp only [Plate.col, Profile.coe_bar, max_eq_left ok.age.le,
    max_eq_left (mul_nonneg ok.age.le
      (le_min zero_le_one (le_max_left 0 t))), Set.indicator]
  split
  · rw [min_max_distrib_left, min_eq_right zero_le_one, max_comm 0, min_comm t, mul_comm]
  · rw [mul_zero]

variable [Ambient R]

theorem Stage.rate_eq (h : Stage P D) (T : Twist b A) [Fintype K.G] (s : Side)
    (ok : u.OK) (d : K.G → S.Flag A) (f w : ℝ → ℝ)
    (hw : ∀ t, w t = u.a * min 1 (max 0 (f t))) (x : (F.slot (u.X K s)).Cut A)
    (hx : ∀ g, (F.proj (u.partition K s) g).cut x = rows F _ (d g) f) :
    k.ht T.bundle u.a (D.read x u.a) = Rotor.rate k T.bundle b.trait u d w := by
  rw [h.read_rows T _ d f x hx (broad K s ok), Rotor.rate]
  simp only [prefix_bar s ok, hw, Seat.draw]

namespace Launch

variable {C B τ : ℝ} (z : Launch P D Q)

theorem fee_le_ht (hx : X.Regular) {w : ℝ} (hw : X.thick.mass < w)
    (x : (F.slot X).Cut Q.full) :
    z.engine.fee x ≤ k.ht z.full.bundle w (D.read x w) := by
  rw [z.fee hx, z.stage.price_add z.fullOK.neutral hx hw]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (mul_nonneg (sub_nonneg.mpr hw.le) (Side.high.mass_nonneg (F.occ x))))

variable [Finite K.G]

theorem cost_le (sky : SkyBound K C) (ok : u.OK)
    (d : K.G → S.Flag Q.core) (r : ℝ) {κ : ℝ} (pos : 0 < κ) :
    z.engine.cost (-r) r ((F.slot _).run Q.corePort (u.wind F .high κ d)) ≤
      Rotor.exposure (Rotor.rate k z.core.bundle b.trait) u d r κ := by
  let := Fintype.ofFinite K.G
  refine eIntegral_mono (fun t => ?_)
  rw [Rack.ge_run]
  refine (z.fee_le_ht (sky.regular _ _) (broad K _ ok) _).trans
    ((z.stage.ht_left z.couple (b.r.neutral _) _ _).trans ?_)
  exact (z.stage.rate_eq z.core _ ok d (fun x => (x-t)/κ) _ (fun _ => rfl) _
    (panel_wind_rows z.stage.slot u _ d pos t)).le

public theorem wind [Fintype I] (sky : SkyBound K C)
    (h : Rotor.Blows Q (Rotor.rate k z.core.bundle b.trait)
      (Rotor.rate k z.full.bundle b.trait) C B τ) :
    z.engine.Wind C B τ where
  packet u ok r κ hr pos le :=
    (z.cost_le sky ok Q.x r pos).trans (h.packet u ok r κ hr pos le)
  keep u ok r hr :=
    (z.cost_le sky ok Q.k r zero_lt_one).trans (h.keep u ok r hr)
  sensor u ok i bound f mono range lip d map := by
    let := Fintype.ofFinite K.G
    refine (z.fee_le_ht (sky.regular _ _) (broad K _ ok) _).trans ?_
    have e (t) : u.a * f t = u.a * min 1 (max 0 (f t)) := by
      rw [max_eq_right (range t).1, min_eq_right (range t).2]
    rw [z.stage.rate_eq z.full _ ok (Q.y i) f (fun t => u.a * f t) e _
      (panel_layer_rows z.stage.slot u _ _ _ f mono map), ← Nat.card_eq_fintype_card]
    exact h.sensor u ok i bound _
      (fun _ _ h => mul_le_mul_of_nonneg_left (mono h) ok.age.le)
      (fun t => ⟨mul_nonneg ok.age.le (range t).1,
        mul_le_of_le_one_right ok.age.le (range t).2⟩) lip

end Launch
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

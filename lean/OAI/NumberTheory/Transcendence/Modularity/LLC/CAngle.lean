module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite

/-!
# The determinant exponent

At full level n, determinant, normalized to be idelic unit, and reduced
modulo n. Used to label connected components and to move volume roots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

def angle (n : ℕ) [NeZero n] : GLAd →* (ZMod n)ˣ :=
  (Units.map (ZHat.mod n).toMonoidHom).comp (Ifd.unit.comp GLAd.det)

lemma val_angle (n : ℕ) [NeZero n] (g) :
    (angle n g).val = ZHat.mod n (Ifd.unit (GLAd.det g)).val := rfl

lemma reduce_angle {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (g) :
    ZMod.unitsMap h (angle n g) = angle m g :=
  Units.ext (ZHat.cast_mod h _)

@[fun_prop] lemma continuous_angle (n : ℕ) [NeZero n] : Continuous (angle n) :=
  (ZHat.continuous_mod n).units_map.comp (Ifd.continuous_unit.comp GLAd.continuous_det)

@[simp] lemma angle_ad (n : ℕ) [NeZero n] (γ : GLQr) :
    angle n (GLQr.ad γ) = 1 := by
  ext
  rw [val_angle, GLQr.det_ad, Ifd.unit_rat γ.property, Units.val_one, map_one]
  rfl

end OAI.NumberTheory.Transcendence.Modularity.LLC

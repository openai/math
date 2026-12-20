module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Meter
public import OAI.NumberTheory.RankCircuits.LT.Whit.Echo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

namespace Verse

def Regal (z : (Ade ℚ)ˣ) : Prop :=
  zen.place.readU z = 1 ∧
    ∀ (p) (v : Spot ℚ (some p)), ‖(v.place.readU z).val‖ = 1

/-- A singer witness adapted to arithmetic Fourier questions. -/
structure Royal (S : Set Primes) (ω : (Ade ℚ)ˣ →* ℂ) (t : Primes → ℂ)
    (f : GL2 (Ade ℚ) → ℂ) extends Singer S ω (fun p _ => t p) f where
  audible : ∃ g, voice f (crown g) ≠ 0
  unit (z) (hz : Regal z) (x) : f (x * diagA z) = f x
  low (p) (hp : p ∉ S) (v : Spot ℚ (some p)) :
    ∀ᶠ z in 𝓝 0, ∀ x, f (x * v.place.postG (lower z)) = f x
  trim (p) (hp : p ∉ S) (v : Spot ℚ (some p)) (z g)
    (ne : voice f (diagA z * crown g) ≠ 0) :
    ‖(v.place.readU z).val‖ = 1

lemma clean (p : Primes) : Good ℚ p where
  large := by simpa using p.prop.one_lt
  fixed := by intros; ext; simp

lemma read_note {p} (v : Spot ℚ (some p)) (z g) :
    v.place.readG (diagA z * crown g) = diagA (v.place.readU z) := by
  rw [map_mul, show v.place.readG (crown g)=1 from crown_root g _ (by simp [sky]), mul_one]
  exact map_diagA ..

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

namespace Royal
variable (h : Royal S ω t f)
include h

lemma up (p) (hp : p ∉ S) (v : Spot ℚ (some p)) (u) (hu : ‖u‖ ≤ 1) (x) :
    f (x * v.place.postG (upper u)) = f x := by
  let y := v.place.postG (upper u)
  let f' (x) := f (x*y)
  have hy : Rooted (badPlaces ℚ S) y := by
    intro w hw
    exact Place.readG_postG_of_ne (show w ≠ v.place by rintro rfl; exact hw ⟨p, hp, rfl⟩) _
  have j := h.toSinger.shift hy
  have k := j.sub h.toSinger
  suffices f' - f = 0 by exact congrFun (sub_eq_zero.mp this) _
  refine voice_detect k.continuous k.root k.cusp ?_
  intro z a ha
  obtain ⟨g, rfl⟩ := crown_full ha
  rw [voice_sub j.continuous h.continuous, Pi.sub_apply, voice_shift]
  unfold y
  rw [upper_echo (read_note ..), h.toSinger.vv_upper, Place.ψ_send]
  rcases eq_or_ne (voice f (diagA z * crown g)) 0 with e|ne
  · rw [e, mul_zero, sub_zero]
  have one := ((clean p).conductor v _).mpr (h.trim p hp v _ _ ne).le u hu
  change v.place.ψ _ = 1 at one
  rw [one, one_mul, sub_self]

lemma vv_unit (x) (z z') (e : Regal (z/z')) :
    voice f (x * diagA z) = voice f (x * diagA z') := by
  have : voice f (x * diagA z' * diagA (z/z')) = voice f (x * diagA z') := by
    rw [← voice_shift, funext (h.unit _ e)]
  simpa only [mul_assoc, ← map_mul, mul_div_cancel] using this

lemma note_sign (a : ℚˣ) (g) : note f (-a) g = note f a g := by
  rw [note, note, (staff_crown ..).eq, (staff_crown a _).eq]
  apply h.vv_unit
  rw [← map_div, neg_div, div_self']
  exact ⟨staff_zen _, by intros; rw [staff_fin]; simp⟩

lemma note_integral {p} (hp : p ∈ S) (v : Spot ℚ (some p)) (a) (g)
    (ne : note f a g ≠ 0) : ‖(a.val : v.F)‖ ≤ 1 := by
  rw [← staff_fin]
  exact h.toSinger.vv_integral hp (clean p) v (read_note v _ g) ne

lemma note_bad {p} (hp : p ∉ S) (v : Spot ℚ (some p)) (a) (g)
    (lo : ‖((a : ℚˣ).val : v.F)‖ < 1) : note f a g = 0 := by
  by_contra ne
  exact lo.ne (by rw [← staff_fin]; exact h.trim p hp v _ _ ne)

end Royal

def pulse (p : Primes) : ℚˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero)

@[simp] lemma val_pulse (p) : (pulse p).val = p.val := rfl

variable {p : Primes}

lemma norm_nat_one (v : Spot ℚ (some p)) (n : ℕ) :
    ‖(n : v.F)‖ = 1 ↔ ¬ p.val ∣ n := by
  rw [← v.norm_ground v.deg_rat, map_natCast]
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  exact Padic.norm_natCast_eq_one_iff.trans p.prop.coprime_iff_not_dvd

lemma pulse_other (v : Spot ℚ (some p)) {q : Primes} (ne : p ≠ q) :
    ‖((pulse q).val : v.F)‖ = 1 := by
  rw [val_pulse, Rat.cast_natCast, norm_nat_one, Nat.prime_dvd_prime_iff_eq p.prop q.prop]
  exact (ne <| Subtype.ext ·)

lemma readU_skip {v w : Place ℚ} (ne : v ≠ w) (u) : v.readU (w.postU u) = 1 :=
  Units.ext (Place.read_post_of_ne ne _)

lemma readU_hit (v : Place ℚ) (u) : v.readU (v.postU u) = u :=
  Units.ext (v.read_post _)

lemma pulse_ratio (v : Spot ℚ (some p)) : Regal (v.P / staff (pulse p)) := by
  refine ⟨by rw [map_div, Spot.P, readU_skip (not_zen v).symm, staff_zen, div_self'], ?_⟩
  intro q w
  rw [map_div, Spot.P, Units.val_div_eq_div_val, norm_div, staff_fin]
  obtain rfl|ne := eq_or_ne q p
  · rw [Subsingleton.elim w v, readU_hit, Spot.coe_pi, val_pulse, Rat.cast_natCast,
        div_self v.norm_p_pos.ne']
  · have : w.place ≠ v.place := fun e => ne (Option.some.inj (congrArg Place.row e))
    rw [readU_skip this, pulse_other w ne]; simp

lemma Regal.inv {z} (h : Regal z) : Regal z⁻¹ :=
  ⟨by rw [map_inv, h.1, inv_one], fun p v => by
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, h.2, inv_one]⟩

lemma Royal.recur (h : Royal S ω t f)
    (hp : p ∈ S) (v : Spot ℚ (some p)) (a : ℚˣ) (ha : ‖(a.val : v.F)‖ ≤ 1) (g) :
    (Real.sqrt (p:ℝ) : ℂ) * (t p * note f a g) =
      p * note f (a * pulse p) g + ω v.P * note f (a / pulse p) g := by
  let x := diagA (staff a)*crown g
  have r := h.toSinger.vv_recur hp (clean p) v (read_note v (staff a) g) (by rwa [staff_fin])
  have z (b : ℚˣ) : note f (a*b) g = voice f (x * diagA (staff b)) := by
    rw [note, map_mul, map_mul, mul_assoc, (staff_crown b _).eq, ← mul_assoc]
  rw [z, div_eq_mul_inv, z, map_inv]
  rw [h.vv_unit _ _ _ (pulse_ratio v), ← map_inv,
    h.vv_unit _ v.P⁻¹ (staff (pulse p))⁻¹ (by simpa only [inv_div_inv, inv_div] using (pulse_ratio v).inv)] at r
  simpa [Spot.rootQ, Spot.size, v.deg_rat] using! r

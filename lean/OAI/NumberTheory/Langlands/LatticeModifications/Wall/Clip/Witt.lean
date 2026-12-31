module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Ideals
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Complete

/-!
Ferry for perfect rings with Witt tag congruent to p modulo the Teichmüller
lift of the parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip


open WittVector

variable {B B' : Type*} [CommRing B] [CommRing B']
  {p : ℕ} [Fact p.Prime]
  {z : WittVector p B} {t : B}

def stamp (z : WittVector p B) : B →*₀ Modulo z where
  toFun x := reduce z (teichmuller p x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp

def changeTag (a : B →+* B') {z' : WittVector p B'}
    (h : WittVector.map a z = z') : Modulo z →+* Modulo z' :=
  modLift ((reduce z').comp (WittVector.map a)) (by rw [RingHom.comp_apply, h, reduce_zero])

lemma changeTag_reduce (a : B →+* B') {z' : WittVector p B'}
    (h : WittVector.map a z = z') (w : WittVector p B) :
    changeTag a h (reduce z w) = reduce z' (WittVector.map a w) := rfl

lemma changeTag_stamp (a : B →+* B') {z' : WittVector p B'}
    (h : WittVector.map a z = z') (x : B) :
    changeTag a h (stamp z x) = stamp z' (a x) :=
  congrArg (reduce z') (map_teichmuller p a x)

structure Wide (t : B) (z : WittVector p B) : Prop where
  char : (p : B) = 0
  perfect : PerfectRing B p
  div : teichmuller p t ∣ p - z

namespace Wide

lemma coeff (x : B) : constantCoeff (teichmuller p x) = x := by simp

variable (h : Wide t z)
include h

private lemma regularP : IsLeftRegular (p : WittVector p B) := by
  intro x y e
  cases subsingleton_or_nontrivial B
  · ext; exact Subsingleton.elim _ _
  · have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h.char
    have := h.perfect
    exact sub_eq_zero.mp (eq_zero_of_p_mul_eq_zero _ (by rw [mul_comm, mul_sub, sub_eq_zero]; exact e))

private lemma dvdP {w : WittVector p B} (hw : constantCoeff w = 0) :
    (p : WittVector p B) ∣ w := by
  cases subsingleton_or_nontrivial B
  · refine ⟨0, ?_⟩; ext; exact Subsingleton.elim _ _
  · have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h.char
    have := h.perfect
    rwa [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]

lemma dvdCoeff : t ∣ constantCoeff z := by
  have := map_dvd constantCoeff h.div
  rwa [coeff, map_sub, map_natCast, h.char, zero_sub, dvd_neg] at this

def residue (h : Wide t z) : Modulo z →+* Modulo t :=
  modLift ((reduce t).comp constantCoeff) (reduce_zero.mpr h.dvdCoeff)

lemma residue_reduce (w : WittVector p B) :
    h.residue (reduce z w) = reduce t (constantCoeff w) := rfl

lemma round (x : B) : h.residue (stamp z x) = reduce t x :=
  congrArg (reduce t) (coeff x)

lemma ker : RingHom.ker h.residue = Ideal.span {stamp z t} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w,rfl⟩ := reduce_surj _ x
    rw [RingHom.mem_ker, h.residue_reduce, reduce_zero] at hx
    rw [Ideal.mem_span_singleton]
    have a : stamp z t ∣ stamp z (constantCoeff w) := map_dvd _ hx
    have b : stamp z t ∣ reduce z p := by
      have := map_dvd (reduce z) h.div
      rwa [map_sub, reduce_zero.mpr (dvd_refl z), sub_zero] at this
    apply (dvd_sub_left a).mp
    exact b.trans (by
      change _ ∣ _ - reduce z (teichmuller p (constantCoeff w))
      rw [← map_sub]
      exact map_dvd _ (h.dvdP (by rw [map_sub, coeff, sub_self])))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, h.round, reduce_zero]

def ferry (h : Wide t z) : Ferry t (Modulo z) where
  lift := stamp z
  residue := h.residue
  round := h.round
  ker := h.ker

private lemma avoid (ht : IsLeftRegular t) {w : WittVector p B}
    (e : z ∣ teichmuller p t * w) : z ∣ w := by
  obtain ⟨u,he⟩ := h.div
  obtain ⟨v,hv⟩ := e
  -- Tw = zv, z = p − Tu; T(w+uv)=pv
  have a : teichmuller p t * (w + u * v) = p * v := by
    rw [mul_add, hv, ← mul_assoc, ← he, ← add_mul, add_sub_cancel]
  have e := congrArg constantCoeff a
  rw [map_mul, coeff, map_mul, map_natCast, h.char, zero_mul, ← mul_zero t] at e
  obtain ⟨x,hx⟩ := h.dvdP (ht e)
  rw [hx, mul_left_comm] at a
  have b := h.regularP a
  refine ⟨x, ?_⟩
  rw [← b, ← mul_assoc, mul_comm u, ← he, sub_mul, ← add_sub_assoc] at hx
  exact add_right_cancel ((sub_eq_iff_eq_add.mp hx).trans (add_comm _ _))

lemma regular (ht : IsLeftRegular t) : IsLeftRegular (stamp z t) := by
  intro x y e
  have d : stamp z t * (x-y) = 0 := by rw [mul_sub, sub_eq_zero]; exact e
  rw [← sub_eq_zero]
  obtain ⟨w,hw⟩ := reduce_surj z (x-y)
  rw [← hw] at d ⊢
  exact reduce_zero.mpr (h.avoid ht (reduce_zero.mp (by rw [map_mul]; exact d)))

lemma detect (ht : IsLeftRegular t) {x y : B} {n : ℕ} (hx : x ∣ t^n)
    (e : stamp z x ∣ stamp z y) : x ∣ y := by
  have := h.perfect
  let g := powMulEquiv B (p^n)
  have hx' : g.symm x ∣ t := by
    have : x ∣ g t := hx.trans (pow_dvd_pow t (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
    simpa only [MulEquiv.symm_apply_apply] using map_dvd g.symm this
  have hxx : (g.symm x)^(p^n) = x := g.apply_symm_apply x
  rw [← hxx] at e ⊢
  rw [map_pow] at e
  exact h.ferry.detect_pow (h.regular ht) hx' _ e

lemma regular_of_dvd (ht : IsLeftRegular t) {x : B} {n : ℕ} (hx : x ∣ t^n) :
    IsLeftRegular (stamp z x) :=
  regular_of_dvd_pow (n := n) (h.regular ht) (by rw [← map_pow]; exact map_dvd _ hx)

end Wide

/-- Double quotient by tag and thickness. -/
abbrev Basin (z : WittVector p B) (r : B) :=
  Modulo (stamp z r)

namespace Basin

def tot (z : WittVector p B) (r : B) : WittVector p B →+* Basin z r :=
  (reduce _).comp (reduce _)

def hand (z : WittVector p B) (r : B) : B →*₀ Basin z r :=
  (reduce _).toMonoidWithZeroHom.comp (stamp z)

lemma tot_surj (z : WittVector p B) (r : B) : Function.Surjective (tot z r) :=
  (reduce_surj _).comp (reduce_surj _)

lemma tot_tag (z : WittVector p B) (r : B) : tot z r z = 0 := by
  rw [tot, RingHom.comp_apply, reduce_zero.mpr (dvd_refl z), map_zero]

lemma tot_teich (z : WittVector p B) (r x : B) : tot z r (teichmuller p x) = hand z r x := rfl

variable {r : B}

lemma hand_zero {x : B} : hand z r x = 0 ↔ stamp z r ∣ stamp z x := reduce_zero

lemma hand_of_dvd {x : B} (h : r ∣ x) : hand z r x = 0 :=
  hand_zero.mpr (map_dvd _ h)

lemma tot_zero (z : WittVector p B) (r : B) : tot z r (teichmuller p r) = 0 :=
  hand_of_dvd dvd_rfl

lemma read (h : Wide t z) (ht : IsLeftRegular t) {n : ℕ} (hr : r ∣ t^n) (x : B) :
    hand z r x = 0 ↔ r ∣ x :=
  ⟨fun e => h.detect ht hr (hand_zero.mp e), hand_of_dvd⟩

section
variable (ψ : WittVector p B →+* B') (hz : ψ z = 0) (hr : ψ (teichmuller p r) = 0)

def pour (hz : ψ z = 0) (hr : ψ (teichmuller p r) = 0) : Basin z r →+* B' :=
  modLift (modLift ψ hz) hr

lemma pour_tot (x : WittVector p B) : pour ψ hz hr (tot z r x) = ψ x := rfl

lemma pour_hand (x : B) : pour ψ hz hr (hand z r x) = ψ (teichmuller p x) := rfl
end

variable {z' : WittVector p B'} {r' : B'} (a : B →+* B')
  (hz : WittVector.map a z = z') (hr : r' ∣ a r)

def change (hz : WittVector.map a z = z') (hr : r' ∣ a r) : Basin z r →+* Basin z' r' :=
  modLift ((reduce _).comp (changeTag a hz)) (by
    rw [RingHom.comp_apply, changeTag_stamp, reduce_zero]
    exact map_dvd _ hr)

lemma change_reduce (x : Modulo z) :
    change a hz hr (reduce _ x) = reduce _ (changeTag a hz x) := rfl

lemma change_tot (x : WittVector p B) :
    change a hz hr (tot z r x) = tot z' r' (WittVector.map a x) := rfl

lemma change_hand (x : B) :
    change a hz hr (hand z r x) = hand z' r' (a x) :=
  congrArg (tot z' r') (map_teichmuller _ _ _)

lemma map_unmod_change (hr' : a r ∣ r') (I : Ideal (Basin z r)) :
    Ideal.map (changeTag a hz) (I.comap (reduce _)) =
      (Ideal.map (change a hz hr) I).comap (reduce _) := by
  refine map_unmod _ ?_ _ (change_reduce a hz hr) I
  rw [changeTag_stamp]
  apply le_antisymm
  · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hr)
  · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hr')

lemma pour_ideal {I : Ideal (Basin z r)} {d : B}
    (hi : I.comap (reduce _) = Ideal.span {stamp z d})
    (ψ : WittVector p B →+* B') (hz : ψ z = 0) (hr : ψ (teichmuller p r) = 0) :
    Ideal.map (pour ψ hz hr) I = Ideal.span {ψ (teichmuller p d)} := by
  have := congrArg (Ideal.map (reduce (stamp z r))) hi
  rw [Ideal.map_comap_of_surjective _ (reduce_surj _), map_principal] at this
  rw [this, map_principal]
  rfl

lemma ideal_iff {I : Ideal (Basin z r)} {d : B} (hd : d ∣ r) :
    I.comap (reduce _) = Ideal.span {stamp z d} ↔ I = Ideal.span {hand z r d} := by
  constructor
  · intro h
    have := congrArg (Ideal.map (reduce (stamp z r))) h
    rw [Ideal.map_comap_of_surjective _ (reduce_surj _), map_principal] at this
    exact this
  · intro h
    change I = Ideal.span {reduce _ (stamp z d)} at h
    rw [h, comap_principal (reduce_surj _), reduce_ker, sup_eq_left,
      Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ hd

/-- Any specialization killing the leftover thickness `e` may cancel `d`. -/
lemma cancel {d e : B} (he : d * e ∣ r) (hd : IsLeftRegular (stamp z d))
    (φ : Basin z r →+* B') (h : φ (hand z r e) = 0)
    (x : Basin z r) (hx : hand z r d * x = 0) : φ x = 0 := by
  obtain ⟨y,rfl⟩ := reduce_surj _ x
  have : stamp z r ∣ stamp z d * y := reduce_zero.mp (by rw [map_mul]; exact hx)
  have := (map_dvd (stamp z) he).trans this
  rw [map_mul] at this
  obtain ⟨w,hw⟩ := this
  rw [mul_assoc] at hw
  rw [hd hw, map_mul, map_mul]
  change φ (hand z r e) * _ = _
  rw [h, zero_mul]

end Basin

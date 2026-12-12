module

public import OAI.NumberTheory.Transcendence.Deep.Tray.PLRing

/-!
# Quotients of pre-log rings

A pre-log homomorphism is the `IsQuot` by `I` if the target has an associated
log structure, the map is strict, and the underlying ring map is quotient
by `I`. So the target satisfies the expected universal property.
Includes specialization `IsModN` for a natural number.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PLRing.Hom

open Function

variable {P Q R : PLRing} {I : Ideal P.A}

/-- A pre-log homomorphism identifying the target with the quotient by `I`
(endowed with associated log). -/
structure IsQuot (f : P.Hom Q) (I : Ideal P.A) : Prop where
  strict : f.log.IsStrict
  isLog : Q.log.IsLog
  surj : Surjective f.ring
  ker : RingHom.ker f.ring = I

namespace IsQuot
variable {f : P.Hom Q} (h : f.IsQuot I)
include h

lemma eq_zero (x) : f.ring x = 0 ↔ x ∈ I := by rw [← h.ker]; rfl

lemma eq (x y) : f.ring x = f.ring y ↔ x - y ∈ I := by
  rw [← sub_eq_zero, ← map_sub, h.eq_zero]

lemma ext (hr : R.log.IsLog) {a b : Q.Hom R} (e : a.comp f = b.comp f) : a = b :=
  (strict_cancel h.strict hr
    (RingHom.ext fun x => by obtain ⟨y, rfl⟩ := h.surj x; exact congr_ring e y)).mp e


lemma cancel (hr : R.log.IsLog) {a b : Q.Hom R} : a.comp f = b.comp f ↔ a = b :=
  ⟨h.ext hr, fun e => e ▸ rfl⟩

section
variable (hr : R.log.IsLog) (g : P.Hom R) (k : I ≤ RingHom.ker g.ring)

def lift : Q.Hom R :=
  desc h.strict hr g _
    (RingHom.liftOfSurjective_comp _ h.surj ⟨g.ring, h.ker.le.trans k⟩)

@[simp] lemma lift_comp : (h.lift hr g k).comp f = g :=
  desc_comp ..

@[simp] lemma lift_ring (x) : (h.lift hr g k).ring (f.ring x) = g.ring x :=
  congr_ring (h.lift_comp hr g k) x

@[simp] lemma lift_map (m) : (h.lift hr g k).map (f.map m) = g.map m :=
  congr_map (h.lift_comp hr g k) m

@[simp] lemma lift_term (z) : (h.lift hr g k).term (f.term z) = g.term z := by
  rw [← comp_term, lift_comp]
end

lemma map_eq_bot : I.map f.ring = ⊥ :=
  (Ideal.map_eq_bot_iff_le_ker _).mpr h.ker.ge

lemma of_comp {g : Q.Hom R} {J} (k : (g.comp f).IsQuot J) :
    g.IsQuot (J.map f.ring) where
  strict := .of_comp k.strict h.strict
  isLog := k.isLog
  surj := .of_comp (g := f.ring) k.surj
  ker := by
    rw [← k.ker, comp_ring, ← RingHom.comap_ker,
      Ideal.map_comap_of_surjective _ h.surj]


lemma isIso_iff (hp : P.log.IsLog) : f.IsIso ↔ I = ⊥ := by
  rw [← h.ker, ← RingHom.injective_iff_ker_eq_bot]
  exact ⟨fun k => k.ring_bijective.injective,
    fun hi => .of_strict hp h.isLog h.strict ⟨hi, h.surj⟩⟩

lemma iso_of_comp {g : Q.Hom R} (k : (g.comp f).IsQuot I) : g.IsIso :=
  ((h.of_comp k).isIso_iff h.isLog).mpr h.map_eq_bot

lemma isThick (hp : P.log.IsLog) (hc : IsCancelMul P.M)
    (hn : ∀ x ∈ I, IsNilpotent x) : f.IsThick :=
  ⟨hp, h.isLog, hc, h.strict, h.surj,
   fun x hx => hn x ((h.eq_zero x).mp hx)⟩

omit h

lemma comp {g : Q.Hom R} {J} (k : g.IsQuot J) (h : f.IsQuot I) :
    (g.comp f).IsQuot (J.comap f.ring) where
  strict := k.strict.comp h.strict
  isLog := k.isLog
  surj := k.surj.comp h.surj
  ker := by rw [comp_ring, ← k.ker, RingHom.comap_ker]

lemma comp_map {g : Q.Hom R} {J : Ideal P.A}
    (k : g.IsQuot (J.map f.ring)) (h : f.IsQuot I) (l : I ≤ J) :
    (g.comp f).IsQuot J := by
  simpa only [Ideal.comap_map_of_surjective' _ h.surj, h.ker, sup_eq_left.mpr l]
    using k.comp h

end IsQuot

lemma IsIso.isQuot {f : P.Hom Q} (h : f.IsIso) (hq : Q.log.IsLog) :
    f.IsQuot ⊥ :=
  ⟨h.strict, hq, h.ring_bijective.surjective,
   (RingHom.injective_iff_ker_eq_bot _).mp h.ring_bijective.injective⟩

lemma IsThick.isQuot {f : P.Hom Q} (h : f.IsThick) :
    f.IsQuot (RingHom.ker f.ring) :=
  ⟨h.strict, h.slog, h.surj, rfl⟩

/-- Log quotient by a natural number. -/
abbrev IsModN (f : P.Hom Q) (n : ℕ) := f.IsQuot (Ideal.span {(n : P.A)})

lemma isModN_mk {f : P.Hom Q} {n : ℕ} (hs : f.log.IsStrict)
    (hq : Q.log.IsLog) (hr : Surjective f.ring)
    (hk : ∀ x, f.ring x = 0 ↔ (n : P.A) ∣ x) : f.IsModN n :=
  ⟨hs, hq, hr, Ideal.ext fun x => (hk x).trans Ideal.mem_span_singleton.symm⟩

lemma span_nat_le_ker (f : P.Hom Q) (n : ℕ) :
    Ideal.span {(n : P.A)} ≤ RingHom.ker f.ring ↔ (n : Q.A) = 0 := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]

namespace IsModN

variable {m n : ℕ} {f : P.Hom Q} (h : f.IsModN n)
include h

lemma kill : (n : Q.A) = 0 := (span_nat_le_ker f _).mp h.ker.ge


lemma kill_multiple (d : n ∣ m) : (m : Q.A) = 0 := by
  have := Nat.cast_dvd_cast (α := Q.A) d
  rwa [h.kill, zero_dvd_iff] at this

lemma zero_iff (x) : f.ring x = 0 ↔ (n : P.A) ∣ x :=
  (h.eq_zero x).trans Ideal.mem_span_singleton

lemma eq_iff (x y) : f.ring x = f.ring y ↔ (n : P.A) ∣ x - y :=
  (h.eq x y).trans Ideal.mem_span_singleton

lemma isIso_iff_kill (hp : P.log.IsLog) : f.IsIso ↔ (n : P.A) = 0 :=
  (h.isIso_iff hp).trans Ideal.span_singleton_eq_bot

/-- Variant of `IsQuot.lift`. -/
abbrev liftN (hr : R.log.IsLog) (g : P.Hom R) (k : (n : R.A) = 0) : Q.Hom R :=
  h.lift hr g ((span_nat_le_ker _ _).mpr k)

lemma liftN_comp (hr : R.log.IsLog) (g : P.Hom R) (k : (n : R.A) = 0) :
    (h.liftN hr g k).comp f = g :=
  h.lift_comp ..

omit h
end IsModN

lemma IsQuot.of_comp_modN {f : P.Hom Q} (h : f.IsQuot I)
    {g : Q.Hom R} {n} (k : (g.comp f).IsModN n) : g.IsModN n := by
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using h.of_comp k


lemma IsModN.comp_dvd {f : P.Hom Q} {g : Q.Hom R} {m n}
    (k : g.IsModN m) (h : f.IsModN n) (d : m ∣ n) : (g.comp f).IsModN m := by
  apply IsQuot.comp_map _ h
  · exact Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast d)
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact k

end OAI.NumberTheory.Transcendence.PLRing.Hom

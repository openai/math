module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-!
# Factorwise gauges and steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E D A R B T : Type} [CommRing A] [CommRing R]
  [CommRing B] [CommRing T]

namespace Gauge

/-- Restrict to one factor. -/
def portion (e : E) : Gauge n E R →* Gauge n Unit R where
  toFun x _ := x e
  map_mul' _ _ := rfl
  map_one' := rfl

lemma portion_ext {x y : Gauge n E R} (h : ∀ e, portion e x = portion e y) : x = y :=
  funext fun e => congrFun (h e) ()

def gatherParts (x : E → Gauge n Unit R) : Gauge n E R := fun e => x e ()

lemma portion_gather (x : E → Gauge n Unit R) (e) : portion e (gatherParts x) = x e := rfl

lemma portion_shiftMap (s : E ≃ D) (f : R →+* T) (x : Gauge n E R) (d) :
    portion d (shiftMap s f x) = map f (portion (s.symm d) x) := rfl

lemma portion_map (f : R →+* T) (x : Gauge n E R) (e) :
    portion e (map f x) = map f (portion e x) := rfl

lemma Congr.portion {I : Ideal R} {x y : Gauge n E R} (h : Congr I x y) (e) :
    Congr I (portion e x) (portion e y) := congrArg (Gauge.portion e) h

end Gauge

variable [Algebra A R] [Algebra B T]

namespace Coset

def portion (e : E) : Coset n E A R → Coset n Unit A R :=
  lift (fun x => mk A (Gauge.portion e x)) <| by
    intros
    rw [map_mul, Gauge.portion_map, mk_mul_map]

lemma portion_mk (e) (x : Gauge n E R) :
    portion e (mk A x) = mk A (Gauge.portion e x) := rfl

lemma portion_ext {x y : Coset n E A R} (h : ∀ e, portion e x = portion e y) : x = y := by
  cases x; cases y
  simp_rw [portion_mk, mk_eq_mk] at h
  choose a ha using h
  refine mk_eq_mk.mpr ⟨Gauge.gatherParts a, Gauge.portion_ext fun e => ?_⟩
  rw [map_mul, Gauge.portion_map, Gauge.portion_gather, ha]

lemma portion_smul (e) (g : Gauge n E R) (x : Coset n E A R) :
    portion e (g • x) = Gauge.portion e g • portion e x := by cases x; rfl

lemma portion_shiftMap (s : E ≃ D) (f : A →+* B) (g : R →+* T)
    (h) (x : Coset n E A R) (d) :
    portion d (shiftMap s f g h x) = map f g h (portion (s.symm d) x) := by cases x; rfl

lemma portion_map (f : A →+* B) (g : R →+* T) (h) (x : Coset n E A R) (e) :
    portion e (map f g h x) = map f g h (portion e x) := by cases x; rfl

lemma close_portions {I : Ideal R} {x y : Coset n E A R} :
    Close I x y ↔ ∀ e, Close I (portion e x) (portion e y) := by
  simp_rw [Close, reduce, ← portion_map]
  exact ⟨by intro h; simp [h], portion_ext⟩

end Coset

namespace Step

open Tori Coset

def singleFactor (s : Step n E) : Step n Unit := s.map (fun _ => ())

set_option backward.isDefEq.respectTransparency.types false in
lemma portion_chord (s : Step n E) (d) (z : Rˣ) :
    Gauge.portion s.factor (s.chord d z) = s.singleFactor.chord d z := by
  suffices h : (fun j => z ^ s.eta d s.factor j) =
      (fun j => z ^ s.singleFactor.eta d () j) from
    funext fun _ => congrArg gdiag h
  simp [eta, singleFactor]

lemma portion_chord_off (s : Step n E) (d) (z : Rˣ) {e} (ne : e ≠ s.factor) :
    Gauge.portion e (s.chord d z) = 1 := by
  have h : (fun j => z ^ s.eta d e j) = 1 := by
    funext j
    simp [eta, ne.symm]
  exact funext fun _ => (congrArg gdiag h).trans (map_one gdiag)

private lemma modifies_chord (s : Step n E) (d : Bool) {z : Rˣ} {L M : Coset n E A R} :
    s.Modifies z L M ↔
      ∃ x, Coset.mk A x = L ∧ Coset.mk A (x * s.chord d z) = M := by
  have sh (x) : Coset.mk A (x * (s.swivel (R := R) d)) = Coset.mk A x := by
    rw [← s.map_swivel d (algebraMap A R), mk_mul_map]
  rw [chord, ← s.swivel_diag]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨_, sh x, ?_⟩
    rw [← mul_assoc, sh, ← mul_assoc, mul_assoc x, s.swivel_self, mul_one]
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨_, sh x, ?_⟩
    rw [mul_assoc, ← mul_assoc x _ (s.swivel d), sh]

variable {s : Step n E} {z : Rˣ} {L M : Coset n E A R}

lemma Modifies.portion (h : s.Modifies z L M) :
    s.singleFactor.Modifies z (portion s.factor L) (portion s.factor M) := by
  obtain ⟨x, rfl, rfl⟩ := (modifies_chord s true).mp h
  rw [modifies_chord _ true, portion_mk, portion_mk, map_mul, portion_chord]
  exact ⟨_, rfl, rfl⟩

lemma Modifies.portion_off (h : s.Modifies z L M) {e} (ne : e ≠ s.factor) :
    Coset.portion e L = Coset.portion e M := by
  obtain ⟨x, rfl, rfl⟩ := (modifies_chord s true).mp h
  rw [portion_mk, portion_mk, map_mul, portion_chord_off _ _ _ ne, mul_one]

variable {t : A} {x : Gauge n E R} {I : Ideal R}

local notation "ι" => algebraMap A R
local notation "incl" => Gauge.map (algebraMap A R)

lemma lift_upper (hz : ι t = z.val)
    (jac : IsLocalHom (Ideal.Quotient.mk (I.comap ι)))
    (h : s.Modifies z (Coset.mk A x) M)
    (hc : Close I (Coset.mk A (x * s.diag z)) M) :
    ∃ u, (∀ i, u i ∈ I.comap ι) ∧
      Coset.mk A (x * incl (s.upper u) * s.diag z) = M := by
  obtain ⟨f, hf, _⟩ := s.exists_stroke (u := 0) hz jac h (.refl ..)
    (by simpa [stroke, upper_zero])
  exact ⟨f x, by simpa only [Pi.zero_apply, sub_zero, stroke] using hf x rfl (.refl ..)⟩

open Escape Bands

lemma lift_strip (hr : s.rank = 1) (hz : ι t = z.val)
    (jac : IsLocalHom (Ideal.Quotient.mk (I.comap ι))) (d)
    (h : s.Modifies z (Coset.mk A x) M)
    (hc : Close I (Coset.mk A (x * s.chord d z)) M) :
    ∃ u : (std n d).Strip E A, u.Small (I.comap ι) ∧
      Coset.mk A (x * incl u.u * s.chord d z) = M := by
  have sh (x) : Coset.mk A (x * (s.swivel (R := R) d)) = Coset.mk A x := by
    rw [← s.map_swivel d ι, mk_mul_map]
  rw [← sh] at h
  rw [chord, ← s.swivel_diag, ← mul_assoc, sh, ← mul_assoc] at hc
  obtain ⟨u, hu, hm⟩ := lift_upper hz jac h hc
  refine ⟨s.pluck d u, s.small_pluck d u hu, ?_⟩
  rw [mul_assoc, ← s.bend d hr, map_mul, map_swivel, ← mul_assoc, sh,
    ← mul_assoc, ← mul_assoc, hm]

end Step
end OAI.NumberTheory.Langlands.LatticeModifications

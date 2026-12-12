module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Augment

/-!
# Symbol on a graded piece of PD

For finite exponent n. The function `PD.symMod` computes a coordinate
of the associated graded element in the basis given by cyclotomic data.

This gives dévissage arguments for families of PD maps, detecting
filtration membership (and equality).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PD

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [FontaineBase p R]
  (e : Cyclo p R) {L : ℕ∞} {n i : ℕ}

/-- Symbol modulo a p-power, in degree i. Only specified in Fil i and i<L. -/
def symMod (i : ℕ) (x : PD p R L n) : Red (p^n) R := by
  classical
  exact if h : 0 < L ∧ x ∈ fil p R L n i then
    θmod h.1 n (graded_surj e h.2).choose else 0

section

variable (hi : (i : ℕ∞) < L) {x y : PD p R L n}
include hi

theorem symMod_eq_iff (hx : x ∈ fil p R L n i) (a : PD p R L n) :
    symMod e i x = θmod (zero_le.trans_lt hi) n a ↔
      x - a * γ L n e i ∈ fil p R L n (i+1) := by
  rw [symMod, dite_eq_left ⟨zero_le.trans_lt hi, hx⟩, ← sub_eq_zero, ← map_sub,
    θmod_zero, ← graded_ker e hi, sub_mul]
  have h := (graded_surj e hx).choose_spec
  constructor
  · intro hh; simpa using add_mem h hh
  · intro hh; simpa using sub_mem hh h

theorem symMod_eq {a : PD p R L n}
    (h : x - a * γ L n e i ∈ fil p R L n (i+1)) :
    symMod e i x = θmod (zero_le.trans_lt hi) n a := by
  refine (symMod_eq_iff e hi ?_ a).mpr h
  rw [← sub_add_cancel x (a * _)]
  exact add_mem (fil_anti (Nat.le_succ i) h) (Ideal.mul_mem_left _ _ (γ_mem ..))

theorem symMod_zero (hx : x ∈ fil p R L n i) :
    symMod e i x = 0 ↔ x ∈ fil p R L n (i+1) := by
  simpa using symMod_eq_iff e hi hx 0

theorem symMod_term (a : PD p R L n) :
    symMod e i (a * γ L n e i) = θmod (zero_le.trans_lt hi) n a :=
  symMod_eq e hi (by simp)

theorem symMod_add (hx : x ∈ fil p R L n i) (hy : y ∈ fil p R L n i) :
    symMod e i (x+y) = symMod e i x + symMod e i y := by
  obtain ⟨a,ha⟩ := graded_surj e hx
  obtain ⟨b,hb⟩ := graded_surj e hy
  rw [symMod_eq e hi ha, symMod_eq e hi hb, ← map_add]
  apply symMod_eq e hi
  rw [add_mul, add_sub_add_comm]
  exact add_mem ha hb

theorem symMod_mul_left (c : PD p R L n) (hx : x ∈ fil p R L n i) :
    symMod e i (c * x) = θmod (zero_le.trans_lt hi) n c * symMod e i x := by
  obtain ⟨a,ha⟩ := graded_surj e hx
  rw [symMod_eq e hi ha, ← map_mul]
  apply symMod_eq e hi
  rw [mul_assoc, ← mul_sub]
  exact Ideal.mul_mem_left _ _ ha

theorem symMod_map {S : Type*} [CommRing S] [FontaineBase p S] (f : R →+* S)
    (hx : x ∈ fil p R L n i) :
    symMod (e.map f) i (map p L n f x) = Red.map (p^n) f (symMod e i x) := by
  obtain ⟨a,ha⟩ := graded_surj e hx
  rw [symMod_eq e hi ha, ← θmod_map]
  exact symMod_eq _ hi (by simpa only [map_sub, map_mul, map_γ] using map_fil f ha)

end

section Detect

variable {I : Type*} {S : I → Type*} [∀ j, CommRing (S j)] [∀ j, FontaineBase p (S j)]
  (f : ∀ j, R →+* S j)
  (det : ∀ a : Red (p^n) R, (∀ j, Red.map (p^n) (f j) a = 0) → a = 0)
include det

theorem fil_detect {x : PD p R L n}
    (hx : ∀ j, map p L n (f j) x ∈ fil p (S j) L n i) :
    x ∈ fil p R L n i := by
  induction i with
  | zero => rw [fil_zero]; trivial
  | succ i ih =>
    have h := ih fun j ↦ fil_anti (Nat.le_succ i) (hx j)
    rcases lt_or_ge (i : ℕ∞) L with hi|hi
    · let e := FontaineBase.root p R
      exact (symMod_zero e hi h).mp (det _ fun j ↦
        (symMod_map e hi (f j) h).symm.trans
          ((symMod_zero _ hi (map_fil (f j) h)).mpr (hx j)))
    · rw [fil_bot hi, Ideal.mem_bot] at h
      simp [h]

theorem detect_eq {x y : PD p R L n}
    (h : ∀ j, map p L n (f j) x = map p L n (f j) y) : x = y :=
  sub_eq_zero.mp (sep fun _ ↦ fil_detect f det fun j ↦ by rw [map_sub, h, sub_self]; exact zero_mem _)

end Detect

theorem map_injective_of_red {S : Type*} [CommRing S] [FontaineBase p S] (f : R →+* S)
    (h : Function.Injective (Red.map (p^n) f)) :
    Function.Injective (map p L n f) :=
  fun _ _ he ↦ detect_eq (fun _ : Unit ↦ f)
    (fun _ ha ↦ h ((ha ()).trans (map_zero _).symm)) (fun _ ↦ he)

end OAI.NumberTheory.Transcendence.Deep.PD

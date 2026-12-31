module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Coset

/-!
# Frames around a square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {x y : Step n E} {γ α : Rˣ} {f g u v : Gauge n E R} {d : Square n E A}

local notation "G" => Gauge.map (algebraMap A R)

/-- Positions in frames around a square. -/
structure Sleeve (d : Square n E A) (x y : Step n E) (γ α : Rˣ) (f k u v : Gauge n E R) :
    Prop where
  g : f * x.diag γ * G d.g = k
  a : f * G d.a = u
  b : u * y.diag α * G d.b = v
  c : v * x.diag γ * G d.c = k * y.diag α

lemma Sleeve.swap (h : d.Sleeve x y γ α f g u v) : d.swap.Sleeve y x α γ u v f g :=
  ⟨h.b, by change _ * G d.a⁻¹ = _; rw [← h.a, map_inv, mul_inv_cancel_right], h.g,
    by change _ * G d.c⁻¹ = _; rw [← h.c, map_inv, mul_inv_cancel_right]⟩

lemma exists_sleeve
    (hg : Coset.mk A (f * x.diag γ) = Coset.mk A g)
    (ha : Coset.mk A f = Coset.mk A u)
    (hb : Coset.mk A (u * y.diag α) = Coset.mk A v)
    (hc : Coset.mk A (v * x.diag γ) = Coset.mk A (g * y.diag α)) :
    ∃ d : Square n E A, d.Sleeve x y γ α f g u v := by
  obtain ⟨i,hi⟩ := Coset.mk_eq_mk.mp hg
  obtain ⟨j,hj⟩ := Coset.mk_eq_mk.mp ha
  obtain ⟨k,hk⟩ := Coset.mk_eq_mk.mp hb
  obtain ⟨l,hl⟩ := Coset.mk_eq_mk.mp hc
  exact ⟨{ g := i, a := j, b := k, c := l }, hi,hj,hk,hl⟩

lemma sleeve_iff (hg : f * x.diag γ * G d.g = g) (ha : f * G d.a = u)
    (hb : u * y.diag α * G d.b = v) :
    d.Sleeve x y γ α f g u v ↔
      (d.map (algebraMap A R)).Valid x y γ.val α.val := by
  rw [valid_unit_iff]
  change _ ↔ x.diag γ * G d.g * y.diag α =
    G d.a * y.diag α * G d.b * x.diag γ * G d.c
  rw [← mul_right_inj (a := f)]
  simp only [← mul_assoc, hg, ha, hb]
  exact ⟨fun h => h.c.symm, fun h => ⟨hg,ha,hb,h.symm⟩⟩

lemma Sleeve.valid (h : d.Sleeve x y γ α f g u v) {s t : A}
    (inj : Function.Injective (algebraMap A R))
    (hs : algebraMap A R s = γ.val) (ht : algebraMap A R t = α.val) :
    d.Valid x y s t := by
  rw [← valid_map_iff inj, hs, ht]
  exact (sleeve_iff h.g h.a h.b).mp h

lemma Valid.sleeve {s t : A} (hd : d.Valid x y s t)
    (hs : algebraMap A R s = γ.val) (ht : algebraMap A R t = α.val)
    (hg : f * x.diag γ * G d.g = g) (ha : f * G d.a = u)
    (hb : u * y.diag α * G d.b = v) :
    d.Sleeve x y γ α f g u v := by
  rw [sleeve_iff hg ha hb, ← hs, ← ht]
  exact hd.map _

lemma Valid.sleeve' {s t : A} (hd : d.Valid x y s t)
    (hs : algebraMap A R s = γ.val) (ht : algebraMap A R t = α.val)
    (hg : f * x.diag γ * G d.g = g) (ha : f * G d.a = u)
    (hc : v * x.diag γ * G d.c = g * y.diag α) :
    d.Sleeve x y γ α f g u v := by
  apply hd.sleeve hs ht hg ha
  exact mul_right_cancel (mul_right_cancel
    ((hd.sleeve hs ht hg ha rfl).c.trans hc.symm))

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

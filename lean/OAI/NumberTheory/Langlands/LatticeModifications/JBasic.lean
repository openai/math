module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import OAI.NumberTheory.Langlands.Witt.Laurent

/-!
# The rational frame group

In the basic case of markings a rational change of frame consists
of simultaneous matrices invariant under Frobenius shifting factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}

namespace J

variable (p k n σ) in
/-- The Frobenius-fixed subgroup. -/
def subgroup : Subgroup (Gauge n E (Laurent p k)) where
  carrier := {g | Gauge.shiftMap σ Laurent.frob.toRingHom g = g}
  one_mem' := map_one _
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv, hx]

end J

variable (p k n σ) in
/-- Rational frame group. -/
def J : Type := (J.subgroup p k n σ : Type)
deriving Group

namespace J

/-- Inclusion as simultaneous matrices. -/
def gauge : J p k n σ →* Gauge n E (Laurent p k) :=
  (subgroup p k n σ).subtype

@[ext]
lemma ext {x y : J p k n σ} (h : gauge x = gauge y) : x = y :=
  Subtype.ext h

lemma gauge_injective : Function.Injective (gauge (p := p) (k := k) (n := n) (σ := σ)) :=
  fun _ _ => ext

@[simp]
lemma fixed (x : J p k n σ) : Gauge.shiftMap σ Laurent.frob.toRingHom (gauge x) = gauge x :=
  x.2

lemma fixed_entry (x : J p k n σ) (e : E) (i j : Fin n) :
    Laurent.frob ((gauge x e).val i j) = (gauge x (σ e)).val i j := by
  have h := congrArg (fun g => ((g : Gauge _ _ _) (σ e)).val i j) (fixed x)
  rw [Gauge.shiftMap_apply, Equiv.symm_apply_apply] at h
  exact h

/-- Constructor from a fixed element. -/
def mk (g : Gauge n E (Laurent p k)) (h : Gauge.shiftMap σ Laurent.frob.toRingHom g = g) :
    J p k n σ :=
  ⟨g, h⟩

@[simp]
lemma gauge_mk (g : Gauge n E (Laurent p k)) (h) :
    gauge (mk (σ := σ) g h) = g := rfl


variable {R S : Type} [CommRing R] [CommRing S] [ZeroCast R p] [ZeroCast S p]
    [PerfectRing R p] [PerfectRing S p]

lemma map_fixed (f : k →+* R) (x : J p k n σ) :
    Gauge.shiftMap σ Laurent.frob.toRingHom (Gauge.map (Laurent.map f) (gauge x)) =
      Gauge.map (Laurent.map f) (gauge x) := by
  apply Eq.trans (b := Gauge.map (Laurent.map f)
      (Gauge.shiftMap σ Laurent.frob.toRingHom (gauge x))) _ (by rw [fixed])
  unfold Gauge.map
  rw [← Gauge.shiftMap_comp_apply, ← Gauge.shiftMap_comp_apply]
  have e : (pfrob R p).comp f = f.comp (pfrob k p) :=
    RingHom.ext fun _ => (map_pow ..).symm
  have h : (Laurent.frob.toRingHom.comp (Laurent.map (p := p) f)) =
      (Laurent.map f).comp Laurent.frob.toRingHom := by
    have := congrArg (Laurent.map (p := p)) e
    simp only [Laurent.map_comp] at this
    exact this
  rw [h]; rfl

/-- Extension on rational gauges. -/
def map (f : k →+* R) : J p k n σ →* J p R n σ where
  toFun x := mk _ (map_fixed f x)
  map_one' := ext (by simp)
  map_mul' _ _ := ext (by simp)

@[simp] lemma gauge_map (f : k →+* R) (x : J p k n σ) :
    gauge (map f x) = Gauge.map (Laurent.map f) (gauge x) := rfl

@[simp] lemma map_id (x : J p k n σ) : map (RingHom.id k) x = x := ext (by simp)

lemma map_comp (g : R →+* S) (f : k →+* R) (x : J p k n σ) :
    map (g.comp f) x = map g (map f x) :=
  ext (by simp [Laurent.map_comp, Gauge.map_comp_apply])

end J
end OAI.NumberTheory.Langlands.LatticeModifications

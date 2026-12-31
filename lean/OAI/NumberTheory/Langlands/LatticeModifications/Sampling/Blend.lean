module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Blending coordinates to repair units -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter Step

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
         {I : Type}

/-- Lifting actor parameters may involve a ring map from a product of
local rings via an ultrafilter, rather than a local ring map. -/
structure Blend (l : Filter I) (f : R →+* S) (π : I → R →+* T) : Prop where
  surj : Function.Surjective f
  split : Function.Bijective (fun x i => π i x)
  family {x} : IsUnit (f x) → ∀ᶠ i in l, IsUnit (π i x)
  germ {x y} : (∀ᶠ i in l, π i x = π i y) → f x = f y

namespace Blend
variable {l : Filter I} {f : R →+* S} {π : I → R →+* T}
    (b : Blend l f π)
include b

lemma joint {x} (h : ∀ i, IsUnit (π i x)) : IsUnit x := by
  choose y hy using fun i => isUnit_iff_exists_inv.mp (h i)
  obtain ⟨a,e⟩ := b.split.surjective y
  exact isUnit_iff_exists_inv.mpr ⟨a,b.split.injective (funext fun i => by
    have ea : π i a = y i := congrFun e i
    simp [ea,hy])⟩


variable {n : ℕ} {E : Type}

omit b in
lemma units {x : MatFamily n E R} :
    IsUnit (MatFamily.map f x) ↔ ∀ i, IsUnit (f (x i).det) := by
  simp only [Pi.isUnit_iff,MatFamily.map_apply,Matrix.isUnit_iff_isUnit_det,RingHom.map_det]

lemma joint_mat {x : MatFamily n E R} (h : ∀ i, IsUnit (MatFamily.map (π i) x)) :
    IsUnit x := by
  simp only [Pi.isUnit_iff,Matrix.isUnit_iff_isUnit_det]
  exact fun j => b.joint fun i => units.mp (h i) j

variable [Finite E]

lemma evt_mat {x : MatFamily n E R} (h : IsUnit (MatFamily.map f x)) :
    ∀ᶠ i in l, IsUnit (MatFamily.map (π i) x) := by
  simp only [units] at h ⊢
  exact eventually_all.mpr fun j => b.family (h j)

omit [Finite E] in
lemma patch {P : I → Prop} (h : ∀ᶠ i in l, P i) (x y : MatFamily n E R) :
    ∃ z, MatFamily.map f z = MatFamily.map f x ∧
      ∀ i, (P i ∧ MatFamily.map (π i) z = MatFamily.map (π i) x) ∨
        MatFamily.map (π i) z = MatFamily.map (π i) y := by
  classical
  choose a e using fun j k u => b.split.surjective fun i =>
    if P i then π i (x j k u) else π i (y j k u)
  refine ⟨fun j => Matrix.of (a j),?_,fun i => ?_⟩
  · ext j k u; exact b.germ (h.mono fun i p => (congrFun (e j k u) i).trans (ite_eq_left p))

  by_cases p : P i
  · refine .inl ⟨p,?_⟩
    ext j k u; exact (congrFun (e j k u) i).trans (ite_eq_left p)
  right
  ext j k u; exact (congrFun (e j k u) i).trans (ite_eq_right p)

lemma gauge : Function.Surjective (Gauge.map (n := n) (E := E) f) := by
  intro x
  obtain ⟨a,ha⟩ := surjective_map_mat b.surj (Gauge.matrix x)
  have u : IsUnit (MatFamily.map f a) := by rw [ha]; exact matrix_isUnit _
  obtain ⟨z,e,m⟩ := b.patch (b.evt_mat u) a 1
  obtain ⟨y,rfl⟩ := exists_gauge (b.joint_mat (x := z) fun i => by
    rcases m i with ⟨h,q⟩|q
    · rwa [q]
    simp [q])
  exact ⟨y, Gauge.matrix_injective (e.trans ha)⟩

lemma edge {s : Step n E} {t t'} (ht : f t = t') :
    Function.Surjective (Edge.map (s := s) f ht) := by
  intro x
  obtain ⟨a,ha⟩ := surjective_map_mat b.surj x.raw
  have u : IsUnit (MatFamily.map f (s.near t a)) := by
    rw [map_near,ht,ha,x.near_raw]
    exact matrix_isUnit _
  obtain ⟨z,e,m⟩ := b.patch (b.evt_mat u) a (1 : s.Edge t).raw
  obtain ⟨y,rfl⟩ := Edge.exists_raw (b.joint_mat (x := s.near t z) fun i => by
    rcases m i with ⟨h,q⟩|q
    · rwa [map_near,q,←map_near]
    rw [map_near,q,←map_near,Edge.near_raw]
    exact (matrix_isUnit _).map _)
  exact ⟨y,Edge.raw_injective ((Edge.raw_map ..).trans (e.trans ha))⟩

end Blend
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

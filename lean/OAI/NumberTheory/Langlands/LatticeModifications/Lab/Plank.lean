module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Planks for presenting narrower label cones

A plank is a finite set of rational vectors; one looks at its resulting
stencil and cone. We use planks to control some finite data like common
pencils when comparing section categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open Euler

/-- A finite set of rational rays, for generating label cones. -/
@[ext] structure Plank (ι : Type) where
  rays : Finset (ι → ℚ)

namespace Plank

variable {ι κ : Type} {p q : Plank ι}

instance : Membership (ι → ℚ) (Plank ι) := ⟨fun p x => x ∈ p.rays⟩

open Classical in
instance : SemilatticeSup (Plank ι) where
  le p q := p.rays ⊆ q.rays
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h k := Plank.ext (Finset.Subset.antisymm h k)
  sup p q := ⟨p.rays ∪ q.rays⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

theorem mem_sup {x} : x ∈ p ⊔ q ↔ x ∈ p ∨ x ∈ q := by
  classical
  exact Finset.mem_union

theorem le_iff : p ≤ q ↔ ∀ ⦃x⦄, x ∈ p → x ∈ q := .rfl

def All (p : Plank ι) (r : (ι → ℚ) → Prop) := ∀ x ∈ p, r x

variable {r : (ι → ℚ) → Prop}

theorem All.mono {t} (h : p.All r) (l : r ≤ t) : p.All t :=
  fun x hx => l x (h x hx)

theorem All.sub (h : q.All r) (l : p ≤ q) : p.All r :=
  fun x hx => h x (l hx)

theorem All.sup (h : p.All r) (k : q.All r) : (p ⊔ q).All r :=
  fun _ hx => (mem_sup.mp hx).elim (h _) (k _)

open Classical in
def map (p : Plank ι) (f : (ι → ℚ) → (κ → ℚ)) : Plank κ :=
  ⟨p.rays.image f⟩

theorem mem_map {f : (ι → ℚ) → (κ → ℚ)} {y} :
    y ∈ p.map f ↔ ∃ x ∈ p, f x = y := by
  classical
  exact Finset.mem_image

theorem map_mem (f : (ι → ℚ) → (κ → ℚ)) {x} (hx : x ∈ p) : f x ∈ p.map f :=
  mem_map.mpr ⟨_, hx, rfl⟩

theorem All.map {f : (ι → ℚ) → (κ → ℚ)} {s} (h : p.All r) (k : ∀ x, r x → s (f x)) :
    (p.map f).All s := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact k x (h x hx)

def ofFamily [Finite κ] (f : κ → ι → ℚ) : Plank ι :=
  ⟨(Set.finite_range f).toFinset⟩

theorem mem_ofFamily [Finite κ] {f : κ → ι → ℚ} {x} :
    x ∈ ofFamily f ↔ ∃ i, f i = x :=
  Set.Finite.mem_toFinset _

theorem family_mem [Finite κ] (f : κ → ι → ℚ) (i) : f i ∈ ofFamily f :=
  mem_ofFamily.mpr ⟨i, rfl⟩

theorem all_family [Finite κ] {f : κ → ι → ℚ} (h : ∀ i, r (f i)) : (ofFamily f).All r := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_ofFamily.mp hx
  exact h i

abbrev Ray (p : Plank ι) := ↥p.rays

def stencil (p : Plank ι) : Stencil p.Ray ι := ⟨0, Subtype.val⟩

def cone [Finite ι] (p : Plank ι) := p.stencil.cone

def Full (p : Plank ι) := p.stencil.Full

theorem Full.stencil (h : p.Full) : p.stencil.Full := h

theorem range_mat {x} (hx : x ∈ p) : x ∈ p.stencil.mat.range :=
  ⟨_, p.stencil.mat_axis ⟨x, hx⟩⟩

theorem range_le (W : Submodule ℚ (ι → ℚ)) (h : p.All (· ∈ W)) :
    p.stencil.mat.range ≤ W := by
  rintro _ ⟨a, rfl⟩
  rw [← map_axis_expansion]
  exact Submodule.sum_mem _ fun i _ =>
    W.smul_mem _ (by rw [p.stencil.mat_axis]; exact h i i.property)

theorem Full.mono (h : p.Full) (l : p ≤ q) : q.Full :=
  fun x => range_le q.stencil.mat.range (p := p) (fun _ hx => range_mat (l hx)) (show
    x ∈ p.stencil.mat.range from h x)

variable [Finite ι]

theorem Full.nn (h : p.Full) {x} (hx : x ∈ p) : p.cone.NN (qr x) :=
  h.stencil.mono_iff.mp le_rfl ⟨x, hx⟩

theorem Full.pos_le (h : p.Full) {L : Lab ι} (hr : p.All (fun x => L.NN (qr x))) :
    p.cone.Pos ≤ L.Pos :=
  h.stencil.mono_iff.mpr fun i => hr i i.property

theorem Full.pos_le_of_le (h : p.Full) (l : p ≤ q) :
    p.cone.Pos ≤ q.cone.Pos :=
  h.pos_le fun _ hx => (h.mono l).nn (l hx)

/-- Safety is determined on the stencil columns. -/
theorem Full.safe (h : p.Full) {M : Lab κ} {f : Route ι κ}
    (hf : f 0 ∈ M.ctube) (hd : p.All (fun x => M.NN (f.vec (qr x)))) :
    f.Safe p.cone M := by
  refine ⟨hf, fun {x} hx => ?_⟩
  refine closure_minimal ?_ (M.closed_nn.preimage f.continuous_vec) hx
  intro a ha
  obtain ⟨b, hb, rfl⟩ := h.stencil.pos.mp ha
  change M.NN (f.vec _)
  rw [← map_axis_expansion _ b, map_sum]
  refine NN.sum _ fun i _ => ?_
  rw [map_smul, rx_axis, Stencil.mat_axis]
  exact (hd i i.property).smul (hb i).le

theorem Full.safe_of_map [Finite κ] (h : p.Full) {f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)}
    {q : Plank κ} (hq : q.Full) (le : p.map f ≤ q) :
    (Route.ofRat f).Safe p.cone q.cone := by
  apply h.safe
  · simpa using q.cone.zero_mem_ctube
  · intro x hx
    simpa using hq.nn (le (map_mem f hx))

theorem full_of_axes (h : ∀ i, axis i ∈ p.stencil.mat.range) :
    p.Full := by
  let := Fintype.ofFinite ι
  intro x
  change x ∈ p.stencil.mat.range
  rw [← sum_smul_axis x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

omit [Finite ι] in
theorem exists_sub (L : Lab ι) (x : ι → ℚ) :
    ∃ a b, L.Pos (qr a) ∧ L.Pos (qr b) ∧ x = a - b := by
  obtain ⟨q, hq⟩ := L.exists_qpos
  obtain ⟨k, hk, fit⟩ := hq.exists_fits (qr x)
  obtain ⟨n, hn⟩ := exists_nat_gt k
  refine ⟨x + n • q, n • q, ?_, ?_, (add_sub_cancel_right ..).symm⟩
  · have hn' := (hq.smul (sub_pos.mpr hn)).add_nn fit.neg_le.nn_sub
    rw [sub_smul, sub_neg_eq_add, ← add_assoc, sub_add_cancel] at hn'
    simpa only [map_add, map_nsmul, Nat.cast_smul_eq_nsmul, add_comm] using hn'
  · simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using hq.smul (hk.trans hn)

theorem exists_full (L : Lab ι) : ∃ p : Plank ι, p.Full ∧ p.All (fun x => L.Pos (qr x)) := by
  choose a b ha hb hab using fun i => exists_sub L (axis i)
  refine ⟨ofFamily a ⊔ ofFamily b, full_of_axes fun i => ?_,
    (all_family ha).sup (all_family hb)⟩
  rw [hab]
  apply Submodule.sub_mem
  · exact range_mat (mem_sup.mpr (.inl (family_mem ..)))
  · exact range_mat (mem_sup.mpr (.inr (family_mem ..)))

/-- A starting plank for a label cone with strictly positive rays. -/
def start (L : Lab ι) : Plank ι := (exists_full L).choose

theorem full_start (L : Lab ι) : (start L).Full := (exists_full L).choose_spec.1

theorem all_start (L : Lab ι) : (start L).All (fun x => L.Pos (qr x)) :=
  (exists_full L).choose_spec.2

def axes (ι : Type) [Finite ι] : Plank ι := ofFamily axis

theorem axis_mem (i : ι) : axis i ∈ axes ι := family_mem _ _

theorem full_axes (ι : Type) [Finite ι] : (axes ι).Full :=
  full_of_axes fun i => range_mat (axis_mem i)

/-- Payability through width positions if all the width axes were included. -/
theorem Full.safe_orthant [Finite κ] (h : p.Full) (f : (κ → ℚ) →ₗ[ℚ] (ι → ℚ))
    (le : (axes κ).map f ≤ p) :
    (Route.ofRat f).Safe (orthant κ) p.cone := by
  let := Fintype.ofFinite κ
  constructor
  · simpa using p.cone.zero_mem_ctube
  · intro x hx
    rw [Route.ofRat_vec, ← map_axis_expansion]
    exact NN.sum _ fun i _ => by
      rw [rx_axis]
      exact (h.nn (le (map_mem f (axis_mem i)))).smul (orthant_nn.mp hx i)

end Plank
end OAI.NumberTheory.Langlands.LatticeModifications.Lab

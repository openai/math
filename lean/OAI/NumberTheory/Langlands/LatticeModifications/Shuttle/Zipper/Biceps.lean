module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Twinned stencil

Used to price joint-year probes via addition on the two exponent panels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

namespace Zipper

open Lab Euler

variable {σ ι : Type}

def fold (σ k : Type) [CommSemiring k] :
    (σ ⊕ σ → k) →ₗ[k] (σ → k) where
  toFun x := (x ∘ Sum.inl) + (x ∘ Sum.inr)
  map_add' _ _ := funext fun _ => add_add_add_comm ..
  map_smul' _ _ := by rw [smul_add]; rfl

variable {k : Type} [CommSemiring k]

lemma fold_axis (i : σ ⊕ σ) :
    fold σ k (axis i) = axis (Sum.elim id id i) := by
  classical
  funext j
  cases i <;> simp [fold, axis_eq_single, Pi.single_apply]

lemma fold_elim (x y : σ → k) : fold σ k (Sum.elim x y) = x + y := rfl

/-- Duplicate directions; same origin, generally used for origin 0. -/
def mirror (s : Stencil σ ι) : Stencil (σ ⊕ σ) ι where
  origin := s.origin
  dir i := s.dir (Sum.elim id id i)

namespace mirror

variable [Finite σ] (s : Stencil σ ι)

lemma mat : (mirror s).mat = s.mat.comp (fold σ ℚ) := by
  apply linearMap_ext
  intro i
  simp [mirror, fold_axis]

lemma full (hs : s.Full) : (mirror s).Full := by
  intro x
  obtain ⟨y, rfl⟩ := hs x
  refine ⟨Sum.elim y 0, ?_⟩
  rw [mat, LinearMap.comp_apply, fold_elim, add_zero]

lemma label (x) : (mirror s).label x = s.label (fold σ ℚ x) := by
  unfold Stencil.label
  rw [mat]
  rfl

lemma label_add (hs : s.origin = 0) (x) : (mirror s).label x =
    s.label (x ∘ Sum.inl) + s.label (x ∘ Sum.inr) := by
  rw [label]
  unfold Stencil.label
  simp only [hs, zero_add, ← map_add]
  rfl

lemma route (z) : (mirror s).route z = s.route (fold σ ℂ z) := by
  have ax {τ : Type} [Finite τ] (t : Stencil τ ι) (i) :
      cx (rx t.mat) (axis i) = rc (qr (t.dir i)) := by
    rw [← rc_axis, cx_rc, rx_axis, Stencil.mat_axis]
  have lin : cx (rx (mirror s).mat) = (cx (rx s.mat)).comp (fold σ ℂ) := by
    apply linearMap_ext
    intro i
    rw [LinearMap.comp_apply, fold_axis, ax, ax]
    rfl
  rw [Stencil.route_apply, Stencil.route_apply, lin]
  rfl

end mirror

lemma fold_tube [Finite σ] {z} (hz : z ∈ (orthant (σ ⊕ σ)).tube) :
    fold σ ℂ z ∈ (orthant σ).tube := by
  rw [orthant_tube] at *
  intro i
  exact add_pos (hz (.inl i)) (hz (.inr i))

lemma fold_ctube [Finite σ] {z} (hz : z ∈ (orthant (σ ⊕ σ)).ctube) :
    fold σ ℂ z ∈ (orthant σ).ctube := by
  rw [orthant_ctube] at *
  intro i
  exact add_nonneg (hz (.inl i)) (hz (.inr i))

end Zipper
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

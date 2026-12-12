module

public import OAI.NumberTheory.Transcendence.Deep.Weil.WeightSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds

/-! The grading operator for local purity via Deligne's splitting. -/

noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil

open Cell Groups

section
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {W F G : ℤ → Submodule ℂ V} {W' F' G' : ℤ → Submodule ℂ V'}
  (h : IsOpposed W F G) (h' : IsOpposed W' F' G')

/-- Euler operator: multiplication by the weight on Deligne pieces. -/
def euler : Module.End ℂ V :=
  h.internal.lift fun i => (i.1+i.2) • (delignePiece W F G i).subtype

lemma euler_apply {i x} (hx : x ∈ delignePiece W F G i) :
    euler h x = (i.1+i.2) • x := by
  rw [euler, h.internal.lift_apply _ hx, LinearMap.smul_apply]; rfl

lemma euler_natural {f : V →ₗ[ℂ] V'} (hf : TripleMap W F G W' F' G' f) (x : V) :
    euler h' (f x) = f (euler h x) := by
  refine h.internal.induction x ?_ (by simp) ?_
  · intro i y hy
    rw [euler_apply h hy, euler_apply h' (hf.map_piece i ⟨y, hy, rfl⟩), map_zsmul]
  · intro _ _ ha hb
    rw [map_add, map_add, ha, hb, ← map_add, ← map_add]

lemma euler_pure (n : ℤ) (ht : W n = ⊤) (hb : ∀ w < n, W w = ⊥) (x : V) :
    euler h x = n • x := by
  have hx : x ∈ W n := ht.symm ▸ Submodule.mem_top
  rw [h.W_eq_part] at hx
  refine DirectSum.part_induction hx ?_ (by simp) ?_
  · intro i hi y hy
    rw [euler_apply h hy]
    rcases (show i.1+i.2 ≤ n from hi).eq_or_lt with e|e
    · rw [e]
    have : y ∈ W (i.1+i.2) := (delignePiece_le_W ..) hy
    rw [hb _ e, Submodule.mem_bot] at this
    simp [this]
  · intro _ _ ha hb
    rw [map_add, ha, hb, smul_add]

end

public theorem Weights.assemblyStep [Geo.Mixed] : Weights :=
  ⟨{
    op X i := euler (X.isOpposed (.id ℂ) i)
    pull f i := euler_natural _ _ (mapsHodge_pullB (.id ℂ) i f)
    boundary f _ _ h := euler_natural _ _ (mapsHodge_δB (.id ℂ) f h)
    pure X _ _ i := euler_pure _ i (projective_W_top _ ℂ X le_rfl)
      (fun _ => projective_W_bot _ ℂ X)
  }⟩

end OAI.NumberTheory.Transcendence.Deep.Weil

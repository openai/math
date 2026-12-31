module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ExpandFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

section algebra
variable {R S X Y : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [Module S Y] [IsScalarTower R S Y] [Module.Flat R S]
  {M : Submodule R X} {x : X}

theorem mem_iff_colon_top : x ∈ M ↔ M.colon {x} = ⊤ := by
  simp [Submodule.colon_eq_top_iff_subset]

theorem mem_expand_iff {p : X →ₗ[R] Y} (hp : IsBaseChange S p) :
    p x ∈ expand S p M ↔ (M.colon {x}).map (algebraMap R S) = ⊤ := by
  rw [mem_iff_colon_top, map_colon_eq hp]

end algebra

variable {k : Type} [CommRing k]

namespace Joint
variable {X : Aff k} {ι : Type*} {U : ι → Aff k} {f : ∀ i, U i ⟶ X}

theorem ideal_mem (hf : Joint f) (flat : ∀ i, IsFlatMap (f i))
    {I : Ideal X.unop} {x : X.unop}
    (h : ∀ i, coeff (f i) x ∈ I.map (coeff (f i))) : x ∈ I := by
  refine mem_iff_colon_top.mpr (hf.ideal_top fun i => ?_)
  let := affAlg (f i)
  have : Module.Flat X.unop (U i).unop := flat i
  exact (mem_expand_iff (IsBaseChange.linearMap X.unop (U i).unop)).mp (h i)

theorem ideal_le (hf : Joint f) (flat : ∀ i, IsFlatMap (f i))
    {I J : Ideal X.unop}
    (h : ∀ i, I.map (coeff (f i)) ≤ J.map (coeff (f i))) : I ≤ J :=
  fun _ hx => hf.ideal_mem flat (fun i => h i (Ideal.mem_map_of_mem _ hx))

theorem eq_of_coeff (hf : Joint f) (flat : ∀ i, IsFlatMap (f i))
    {x y : X.unop} (h : ∀ i, coeff (f i) x = coeff (f i) y) : x = y := by
  have h0 : x - y ∈ (⊥ : Ideal X.unop) := hf.ideal_mem flat (fun i => by simp [h])
  simpa [sub_eq_zero] using h0

end Joint

namespace Locally
variable {D : Display k} [IsSite D] {X : D.Test} {x y : X.base.unop}
  {I J : Ideal X.base.unop}

theorem ideal_mem
    (h : Locally X (fun _ g => coeff (baseMap g) x ∈ I.map (coeff (baseMap g)))) :
    x ∈ I := by
  obtain ⟨c, hc⟩ := h.vcover
  exact c.covering.joint.ideal_mem (fun i => (c.vflat i).flat) hc

theorem ideal_le
    (h : Locally X (fun _ g => I.map (coeff (baseMap g)) ≤ J.map (coeff (baseMap g)))) :
    I ≤ J := by
  obtain ⟨c, hc⟩ := h.vcover
  exact c.covering.joint.ideal_le (fun i => (c.vflat i).flat) hc

theorem eq_of_coeff
    (h : Locally X (fun _ g => coeff (baseMap g) x = coeff (baseMap g) y)) : x = y := by
  obtain ⟨c, hc⟩ := h.vcover
  exact c.covering.joint.eq_of_coeff (fun i => (c.vflat i).flat) hc

end Locally
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

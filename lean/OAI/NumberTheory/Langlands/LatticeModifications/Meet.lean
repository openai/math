module

public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Pencil narrowing when tubes meet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe Lab

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι} {s : Stencil σ ι}

private lemma stencil_im (s : Stencil σ ι) (z) : im (s.route z) = s.route.vec (im z) := by
  have : s.route 0 = -rc (qr s.origin) := by simp [Stencil.route]
  rw [Route.im_run, this, map_neg, im_rc, neg_zero, zero_add]

private lemma pullLab (c : ∃ z ∈ upper, s.route z ∈ L.tube) :
    ∃ K : Lab σ, ∀ z, z ∈ K.tube ↔ z ∈ upper ∧ s.route z ∈ L.tube := by
  obtain ⟨z, a, b⟩ := c
  change L.Pos (im _) at b
  rw [stencil_im] at b
  let K : Lab σ := {
    Pos x := (orthant σ).Pos x ∧ L.Pos (s.route.vec x)
    add h g := ⟨(orthant σ).add h.1 g.1, by rw [map_add]; exact L.add h.2 g.2⟩
    smul t h := ⟨(orthant σ).smul t h.1, by rw [map_smul]; exact L.smul t h.2⟩
    exists_pos := ⟨im z, a, b⟩
    isOpen := (orthant σ).isOpen.inter (L.isOpen.preimage s.route.continuous_vec)
  }
  refine ⟨K, fun w => ?_⟩
  change _ ↔ _ ∧ L.Pos (im _)
  rw [stencil_im]
  rfl

private lemma stencil_id : ∃ t : Stencil σ σ, ∀ z, t.route z = z := by
  classical
  let t : Stencil σ σ := ⟨0, fun i j => if i = j then 1 else 0⟩
  have mat : t.mat = LinearMap.id := by
    apply LinearMap.ext; intro x; funext j
    simp [Stencil.mat, Euler.columns_apply, t]
  refine ⟨t, fun z => ?_⟩
  rw [Stencil.route, mat, Route.ofRat_id]
  simp [t]

lemma Light.Shines.squeeze [PricingAPI]
    {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
    {M : Metal} {j : Light C M d} {r : ℝ} (h : Light.Shines j L s p r) (m : M.Good)
    (c : ∃ z ∈ upper, s.route z ∈ L.tube) {X Y} (x : j.Lit X) (y : j.Lit Y) :
    ∃ z ∈ upper, s.route z ∈ L.tube ∧
      (p (s.route z)).Ioc (-1/2) (-1/2+1) X ∧ (p (s.route z)).Ioc (-1/2) (-1/2+1) Y := by
  obtain ⟨K,k⟩ := pullLab c
  obtain ⟨t,T⟩ := stencil_id (σ := σ)
  have cv : t.Covers K := fun z hz => ⟨z, ((k z).mp hz).1, T z⟩
  have g : Light.Shines j K t (fun z => p (s.route z)) r := by
    intro z a b
    rw [T] at b ⊢
    exact h a ((k z).mp b).2
  obtain ⟨a,A⟩ := Filter.eventually_atTop.mp (x.and y)
  obtain ⟨z, b, e, n⟩ := g.narrow m cv a (e := 1/2) (by norm_num)
  rw [T] at e n
  refine ⟨z, b, ((k z).mp e).2, ?_⟩
  rw [neg_div, show -(1/2 : ℝ)+1 = 1/2 by norm_num]
  exact ⟨n _ fun _ i => (A _ i).1, n _ fun _ i => (A _ i).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications

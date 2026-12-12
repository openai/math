module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Center

/-!
# Cold price of the mask

Its volume is exactly affine. Adapts and reuses
OAI.NumberTheory.Transcendence.PeriodRelations.Score.Paint.Solo.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat

variable {n : ℕ} {X Y : Type}

lemma rent_mix (X : Type) [Fintype X] (R : ℝ) (p q : Pos n) (t : ℝ) :
    mix t (rent X R p, rent X R q) = rent X R ((1-t) • p + t • q) := by
  simp only [mix, rent_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

namespace Mask

def legs (X : Type) (R : ℝ) (p q : Pos n) : Layout Legs (Port X n) :=
  layout X (-R,-R) (R,R) (fun i => (p.1 i, q.1 i)) (fun i => (p.2 i, q.2 i))

lemma legs_map (X : Type) [Fintype X] [Nonempty X] (R : ℝ) (p q : Pos n) (t : ℝ) :
    (legs X R p q).map (mix t) = (portLayout X R ((1-t) • p + t • q)).net := by
  simp only [legs, layout, side, Layout.map_prod, Layout.map_pi, Layout.map_atom, mix_diag]
  rfl

lemma side_supp (X : Type) {S : Type} {a : S} {b : Fin n → S}
    {u : Set S} (ha : a ∈ u) (hb : ∀ i, b i ∈ u) :
    (side X a b).supp ⊆ u :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ha))
    ((Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (hb i)))))

lemma modem_sites (X : Type) [Fintype X] [Nonempty X] (R : ℝ) (p : Pos n) :
    (portLayout X R p).sites ⊆ p.palette R := by
  have k : (portLayout X R p).net.supp ⊆ p.palette R :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      (side_supp X (p.left_mem R) (p.b_mem R)) (side_supp X (p.right_mem R) (p.t_mem R)))
  intro y hy
  rcases (PortLayout.mem_sites ..).mp hy with rfl|h
  · exact p.zero_mem R
  · exact k h

end Mask

namespace Chart
variable [Fintype X] [Fintype Y] {g : AddCommGroup X} {k : AddCommGroup Y}
variable (c : Chart g k n)

def patch (R : ℝ) (p q : Pos n) : Patch Y where
  port := Mask.Port X n
  net := Mask.legs X R p q
  mat := c.mat
  surj := c.mat_surj
  pay := (rent X R p, rent X R q)

lemma patch_tile (R : ℝ) (p q : Pos n) (t : ℝ) :
    (c.patch R p q).tile t = c.mask R ((1-t) • p + t • q) := by
  simp only [patch, Patch.tile]
  rw [Mask.legs_map, rent_mix]
  rfl

namespace Clear
variable {c} (h : c.Clear)
variable {v : Profile} (hv : v.Tight) {R : ℝ} {p : Pos n}
include h hv

lemma nonpos (hp : ‖p‖ ≤ R) (s : Side) : income v s (c.mask R p) ≤ 0 :=
  let ⟨_,e⟩ := h p
  (couples_mask e hv hp).income_nonpos hv s

variable (hc : OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v)
include hc

lemma income_eq (hp : ‖p‖ ≤ R) (s : Side) : income v s (c.mask R p) = 0 := by
  have hm := income_mid hv hc s (c.patch R p (-p))
  rw [patch_tile, patch_tile, patch_tile, show (1 - (1:ℝ)/2) = 1/2 by norm_num,
    ← smul_add] at hm
  simp at hm
  have h0 := c.center hv hc s ((norm_nonneg _).trans hp)
  refine (h.nonpos hv hp s).antisymm ?_
  linarith only [hm, h0, h.nonpos hv ((norm_neg p).trans_le hp) s]

lemma mask_spot (hp : ‖p‖ ≤ R) : Spot v (p.palette R) (c.mask R p) :=
  ⟨c.field_mat _, (Mask.modem_sites ..).trans (Finset.subset_insert ..),
    h.income_eq hv hc hp⟩

/-- Cold deterministic volume. *Arithmetic estimates* Lemma B.15 (finite volume part). -/
lemma frost_mask (hp : ‖p‖ ≤ R) (s : Side) :
    (c.mask R p).gen.coldVolume v s 0 =
      (2*R*n + ((∑ i, p.1 i) - ∑ i, p.2 i)/2) * Real.log (Fintype.card X) := by
  have e := h.income_eq hv hc hp s
  change (c.mask R p).gen.coldVolume v s 0 + rent X R p = 0 at e
  rw [rent_eq, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

end Clear
end Chart
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

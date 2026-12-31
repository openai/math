module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell.CellBasic

/-!
# Triangular calculation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

variable {H : Ac.{0}} {X Y X' Y' : H}

/-- Lower triangular matrix. -/
def tri (f : Mor X Y) (b : Mor X Y') (g : Mor X' Y') :
    Mor (bip X X') (bip Y Y') :=
  bip.fst ≫ₐ f ≫ₐ bip.inl + bip.fst ≫ₐ b ≫ₐ bip.inr + bip.snd ≫ₐ g ≫ₐ bip.inr

theorem tri_sum {ι : Type} [Fintype ι]
    (f : ι → Mor X Y) (b : ι → Mor X Y') (g : ι → Mor X' Y') :
    tri (∑ i, f i) (∑ i, b i) (∑ i, g i) = ∑ i, tri (f i) (b i) (g i) := by
  simp only [tri, Mor.sum_seq, Mor.seq_sum, Finset.sum_add_distrib]

section

variable [Abel H]

theorem ker_tri {f : Mor X Y} {b : Mor X Y'} {g : Mor X' Y'} {w} :
    w ∈ (tri f b g).ker ↔
    f (bip.fst.act w) = 0 ∧ b (bip.fst.act w) + g (bip.snd.act w) = 0 := by
  rw [Mor.mem_ker]
  have e : tri f b g w =
      bip.pair (f (bip.fst.act w)) (b (bip.fst.act w) + g (bip.snd.act w)) := by
    simp [tri, bip.pair, add_assoc]
  rw [e]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (bip.fst.act ·) h, by simpa using congrArg (bip.snd.act ·) h⟩
  · rintro ⟨h, h'⟩; rw [h,h',bip.pair_zero_zero]

/-- First component of the triangular kernel. -/
def proj (f : Mor X Y) (b : Mor X Y') (g : Mor X' Y') :
    Mor (tri f b g).ker.obj X :=
  (tri f b g).ker.incl ≫ₐ bip.fst

theorem range_proj {f : Mor X Y} {b : Mor X Y'} {g : Mor X' Y'}
    (c : Cell f g) (h : c.d = c.i ≫ₐ b ≫ₐ c.p) :
    (proj f b g).range = (c.d.ker.incl ≫ₐ c.i).range := by
  apply Sb.ext
  intro x
  rw [Mor.mem_range, Mor.mem_range]
  simp only [proj, Mor.seq_apply]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨fx, s⟩ := ker_tri.mp ((tri f b g).ker.incl_mem u)
    obtain ⟨z,e⟩ := c.ker.exists_of_eq_zero fx
    have m : z ∈ c.d.ker := by
      rw [Mor.mem_ker, h, Mor.seq_apply, Mor.seq_apply, e, eq_neg_of_add_eq_zero_left s,
        Mor.map_neg, c.coker.apply_eq_zero, neg_zero]
    obtain ⟨v,rfl⟩ := Sb.mem_iff.mp m
    exact ⟨v,e⟩
  · rintro ⟨v,rfl⟩
    have dz := c.d.exact_ker.apply_eq_zero v
    have k : c.p (b (c.i (c.d.ker.incl v))) = 0 := by
      rw [← Mor.seq_apply, ← Mor.seq_apply, ← h]; exact dz
    obtain ⟨y,e⟩ := c.coker.exists_of_eq_zero k
    have m : bip.pair (c.i (c.d.ker.incl v)) (-y) ∈ (tri f b g).ker := by
      simp only [ker_tri, bip.fst_pair, bip.snd_pair]
      exact ⟨c.ker.apply_eq_zero _, by rw [Mor.map_neg, e, add_neg_cancel]⟩
    obtain ⟨u,eu⟩ := Sb.mem_iff.mp m
    exact ⟨u, by rw [eu, bip.fst_pair]⟩

theorem ker_proj (f : Mor X Y) (b : Mor X Y') (g : Mor X' Y') :
    ((proj f b g).ker.incl ≫ₐ (tri f b g).ker.incl).range =
      (g.ker.incl ≫ₐ bip.inr).range := by
  apply Sb.ext; intro w
  simp only [Mor.mem_range, Mor.seq_apply]
  constructor
  · rintro ⟨x,rfl⟩
    let w := (tri f b g).ker.incl ((proj f b g).ker.incl x)
    have m : w ∈ (tri f b g).ker := Sb.incl_mem ..
    have e : bip.fst.act w = 0 := by
      unfold w; rw [← Mor.seq_apply]; exact (proj f b g).exact_ker.apply_eq_zero x
    have s := (ker_tri.mp m).2
    rw [e, b.map_zero, zero_add] at s
    obtain ⟨z,hz⟩ := g.exact_ker.exists_of_eq_zero s
    refine ⟨z, ?_⟩
    simpa only [bip.pair, e, Mor.map_zero, zero_add, hz] using bip.pair_eta w
  · rintro ⟨x,rfl⟩
    let w := (bip.inr : Mor X' (bip X X')) (g.ker.incl x)
    have e : bip.fst.act w = 0 := by unfold w; rw [← Mor.seq_apply]; simp
    have m : w ∈ (tri f b g).ker := by
      rw [ker_tri, e, Mor.map_zero, Mor.map_zero, zero_add]
      refine ⟨rfl, ?_⟩
      unfold w
      rw [← Mor.seq_apply _ bip.snd, bip.inr_snd, Mor.aid_apply]
      exact g.exact_ker.apply_eq_zero _
    obtain ⟨u,hu⟩ := Sb.mem_iff.mp m
    have k : proj f b g u = 0 := by rw [proj, Mor.seq_apply, hu, e]
    obtain ⟨z,rfl⟩ := (proj f b g).exact_ker.exists_of_eq_zero k
    exact ⟨z,hu⟩

end

open Wk Kronecker

theorem pencil_tri {A : Ac.{0}} [Tensor A] {T : ActionA H A}
    {ι : Type} [Fintype ι] {F G : Strict T}
    (f : ι → Mor F F) (b : ι → Mor F G) (g : ι → Mor G G) (D) :
    app (pencil fun i => tri (f i) (b i) (g i)) D =
      tri (app (pencil f) D) (app (pencil b) D) (app (pencil g) D) := by
  rw [app_pencil, app_pencil, app_pencil, app_pencil]
  erw [tri_sum]
  apply Finset.sum_congr rfl
  intro i _
  change tri (app (f i) _) (app (b i) _) (app (g i) _) ≫ₐ
      bip.map ((af F).map (edge D i)) ((af G).map (edge D i)) = _
  simp [tri, Mor.add_seq]

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Block
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Batch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Grand
public import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Two transports for the reactor

Assembly commutes with matrices and lattice operations; landing
commutes with shears, block inclusions and batching.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle ED
open scoped Ac

variable {I J : Type} [Fintype I] [Fintype J]

open scoped Classical in
private def rowMat (I J : Type) [Fintype I] [Fintype J] (i : I) :
    Matrix (Col.num (I × J)).pos (Col.num J).pos K0 :=
  (Matrix.of fun a j ↦ if (i, j) = a then 1 else 0).submatrix
    (Col.positions (I × J)).symm (Col.positions J).symm

private lemma rowMat_eq {C : Ac} {X : C} (s : K0 →+* Mor X X) (i : I) :
    (Col.num J).lin (Col.num (I × J)) s (rowMat I J i) = rowIn X I J i := by
  classical
  rw [rowMat, ← Col.lin_copies, rowIn_lin X I J s]

lemma join_prod {C : Ac} [Abel C] {X Y : C} (u : Sb X) (v : Sb Y) :
    u.prod v = bip.inl.push u ⊔ bip.inr.push v :=
  eq_of_forall_ge_iff fun _ ↦ by rw [Sb.prod_le, sup_le_iff, Mor.push_le_iff, Mor.push_le_iff]

namespace Foil

variable {G D : Ac.{0}} [Abel G] [Abel D]
variable {Λ : Type} {X : Λ → G} {Y : D}
variable {s : ∀ l, K0 →+* Mor (X l) (X l)} {t : K0 →+* Mor Y Y}
variable {f : Assembly X Y} (hf : Foil s t f)
variable (c d : Col)

include hf

lemma inl (u) :
    f (c.plus d) (fun l ↦ bip.inl.push (u l)) = bip.inl.push (f c u) := by
  simpa only [lin_west] using hf.matrix c (c.plus d) (west _ c d) u

lemma inr (u) :
    f (c.plus d) (fun l ↦ bip.inr.push (u l)) = bip.inr.push (f d u) := by
  simpa only [lin_east] using hf.matrix d (c.plus d) (east _ c d) u

lemma shear (M : Matrix d.pos c.pos K0) (u) :
    f (c.plus d) (fun l ↦ (bip.shear (c.lin d (s l) M)).hom.push (u l)) =
      (bip.shear (c.lin d t M)).hom.push (f (c.plus d) u) := by
  simpa only [lin_shear] using hf.matrix (c.plus d) (c.plus d) (shearMat _ _ M) u

lemma sum {A : Type} (a : Finset A) (u : A → ∀ l, Sb (c.eval (X l))) :
    f c (fun l ↦ a.sup (fun i ↦ u i l)) = a.sup (fun i ↦ f c (u i)) := by
  classical
  induction a using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty]
    exact hf.bot c
  | @insert i a _ ih =>
    simp only [Finset.sup_insert]
    rw [← ih, ← hf.sup]
    rfl

lemma batching (u : I → ∀ l, Sb (CopiesOn (X l) J)) :
    f (Col.num (I × J)) (fun l ↦ batch (fun i ↦ u i l)) =
      batch (fun i ↦ f (Col.num J) (u i)) := by
  simp only [batch_eq_sup]
  rw [hf.sum]
  congr 1
  funext i
  simpa only [rowMat_eq] using hf.matrix _ _ (rowMat I J i) (u i)

lemma pair (u : ∀ l, Sb (c.eval (X l))) (v : ∀ l, Sb (d.eval (X l))) :
    f (c.plus d) (fun l ↦ (u l).prod (v l)) = (f c u).prod (f d v) := by
  simp only [join_prod]
  rw [← hf.inl, ← hf.inr, ← hf.sup]
  rfl

end Foil

namespace Grand.Lands

open Filter Topology

variable {Ω : Type} {U : UFrame Ω}
variable {G D : Ac.{0}}
  [Abel G] [Measured G] [LengthComplete G]
  [Abel D] [Measured D] [LengthComplete D]
variable {X : Ω → G} {Y : D}
variable {s : ∀ ω, K0 →+* Mor (X ω) (X ω)} {t : K0 →+* Mor Y Y}
variable {k : Grand X Y} (h : k.Lands s t) (hs : k.Spans U)
variable (c d : Col)

include hs in
private lemma by_rank {u} {v} (le : v ≤ k.land c u)
    (r : Tendsto (fun ω ↦ rk (u ω)) U.f (𝓝 (rk v))) :
    k.land c u = v :=
  (eq_of_le_of_rk_ge le (tendsto_nhds_unique (hs.rank c u) r).le).symm

include h hs

lemma pair (u : ∀ ω, Sb (c.eval (X ω))) (v : ∀ ω, Sb (d.eval (X ω))) :
    k.land (c.plus d) (fun ω ↦ (u ω).prod (v ω)) = (k.land c u).prod (k.land d v) := by
  apply by_rank hs
  · simp only [join_prod]
    apply sup_le
    · have p := h c (c.plus d) (west _ c d) u
      simp only [lin_west] at p
      exact p.trans (hs.mono _ fun _ ↦ le_sup_left)
    · have p := h d (c.plus d) (east _ c d) v
      simp only [lin_east] at p
      exact p.trans (hs.mono _ fun _ ↦ le_sup_right)
  · simp only [Sb.rk_eq, Length.sb_prod]
    exact (hs.rank c u).add (hs.rank d v)

lemma shear (M : Matrix d.pos c.pos K0) (u) :
    k.land (c.plus d) (fun ω ↦ (bip.shear (c.lin d (s ω) M)).hom.push (u ω)) =
      (bip.shear (c.lin d t M)).hom.push (k.land (c.plus d) u) := by
  apply by_rank hs
  · simpa only [lin_shear] using h (c.plus d) (c.plus d) (shearMat c d M) u
  · simp only [Sb.rk_eq, Length.sb_push_monic _ (bip.shear _).hom_monic]
    exact hs.rank (c.plus d) u

lemma batching (u : I → ∀ ω, Sb (CopiesOn (X ω) J)) :
    k.land (Col.num (I × J)) (fun ω ↦ batch (fun i ↦ u i ω)) =
      batch (fun i ↦ k.land (Col.num J) (u i)) := by
  apply by_rank hs
  · apply batch_le.mpr
    intro i
    have p := h _ _ (rowMat I J i) (u i)
    simp only [rowMat_eq] at p
    exact p.trans (hs.mono _ fun ω ↦ (batch_le (u := fun i ↦ u i ω)).mp le_rfl i)
  · simp only [Sb.rk_eq, length_batch]
    exact tendsto_finsetSum _ fun i _ ↦ hs.rank (Col.num J) (u i)

end Grand.Lands

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull

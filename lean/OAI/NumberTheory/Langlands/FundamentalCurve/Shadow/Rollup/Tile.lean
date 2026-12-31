module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Tooth
public import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.Ctx.ShapeBasic

/-!
# Finite packing by common tensor context

A tile presents X inside a larger Z. Switch its two appearances by
a structural isomorphism, hence giving a tooth that implements this
exact swap of positions. Compatible tile pairs thereby yield fusion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac

variable {α : Type}

structure Tile (Z X : Ctx α) where
  Y : Ctx α
  e : (Y.pair X).Iso Z

namespace Tile

open CategoryTheory.Langlands
open Ctx.Iso
variable {Z X T : Ctx α}

def swap (Z X T : Ctx α) : ((Z.pair X).pair T).Iso ((Z.pair T).pair X) :=
  ((braid Z X).pair (refl T)).trans ((assoc X Z T).trans (braid X (Z.pair T)))

variable (t : Tile Z X)

def pin (i : X.pos) : Z.pos := t.e (.inr i)

theorem injective : Function.Injective t.pin :=
  t.e.equiv.injective.comp Sum.inr_injective

def flip : (Z.pair X).Iso (Z.pair X) :=
  (t.e.symm.pair (refl _)).trans
    ((swap _ _ _).trans (t.e.pair (refl _)))

theorem to_pin (i) : t.flip (.inr i) = Sum.inl (t.pin i) := rfl

theorem of_pin (i) : t.flip (.inl (t.pin i)) = Sum.inr i := by
  rw [flip, trans_apply, pair_inl,pin,symm_apply_apply]
  rfl

theorem off_pin (k : Z.pos) (h : ∀ i, t.pin i ≠ k) :
    t.flip (.inl k) = Sum.inl k := by
  obtain ⟨i,rfl⟩ : ∃ i, t.e i = k := t.e.equiv.surjective k
  cases i with
  | inr i => exact (h i rfl).elim
  | inl =>
    rw [flip, trans_apply, pair_inl, symm_apply_apply]
    rfl

section

variable (u : Tile Z T) (v : Tile Z (X.pair T))

private theorem pair_flip
    (a : ∀ i, v.pin (.inl i) = t.pin i) (b : ∀ i, v.pin (.inr i) = u.pin i) :
    (assoc Z X T).trans (v.flip.trans (assoc Z X T).symm) =
      ((swap Z X T).trans
        ((u.flip.pair (refl _)).trans (swap Z X T).symm)).trans
          (t.flip.pair (refl _)) := by
  have dis i j : t.pin i ≠ u.pin j := by
    rw [← a, ← b]
    exact v.injective.ne Sum.inl_ne_inr
  apply Ctx.Iso.ext
  rintro ((k|i)|j)
  · change (assoc Z X T).symm (v.flip (.inl k)) =
      (t.flip.pair (Ctx.Iso.refl T))
        ((swap Z X T).symm (.inl (u.flip (.inl k))))
    by_cases h : ∃ i, v.pin i = k
    · obtain ⟨i,rfl⟩ := h
      rw [of_pin]
      cases i with
      | inl i =>
        rw [a,u.off_pin _ (fun j => (dis i j).symm)]
        exact congrArg Sum.inl (t.of_pin i).symm
      | inr j =>
        rw [b,of_pin]
        rfl
    · have off i := fun e => h ⟨i,e⟩
      have ht i : t.pin i ≠ k := by rw [← a]; exact off _
      have hu j : u.pin j ≠ k := by rw [← b]; exact off _
      rw [v.off_pin _ off, u.off_pin _ hu]
      exact congrArg Sum.inl (t.off_pin k ht).symm
  · exact congrArg Sum.inl (congrArg Sum.inl (a i))
  · change Sum.inl (Sum.inl (v.pin (.inr j))) = Sum.inl (t.flip (.inl (u.pin j)))
    rw [b,t.off_pin _ (fun i => dis i j)]

end

variable {C : Ac} [Tensor C] (L : α → C)

def tooth : Tooth (Z.eval L) (X.eval L) :=
  ⟨t.Y.eval L, t.e.coh L⟩

theorem coh_swap (Z X T : Ctx α) :
    (swap Z X T).coh L = tSwapRight (Z.eval L) (X.eval L) (T.eval L) := by
  rw [swap, coh_trans,coh_pair,coh_braid,coh_refl,coh_trans,coh_assoc,coh_braid]
  rfl

theorem coh_flip : (t.flip.coh L).hom = (t.tooth L).flip := by
  rw [flip,coh_trans,coh_trans,coh_pair,coh_symm,coh_swap,coh_pair,coh_refl]
  rfl

theorem fuse (u : Tile Z T) (v : Tile Z (X.pair T))
    (a : ∀ i, v.pin (.inl i) = t.pin i) (b : ∀ i, v.pin (.inr i) = u.pin i) :
    (t.tooth L).Fuse (u.tooth L) (v.tooth L) := by
  have h := congrArg (fun e => (Ctx.Iso.coh e L).hom) (pair_flip t u v a b)
  simp only [coh_trans,coh_symm,coh_pair,coh_refl,coh_assoc,coh_swap] at h
  rw [Tooth.Fuse, ← coh_flip, ← coh_flip, ← coh_flip]
  exact h

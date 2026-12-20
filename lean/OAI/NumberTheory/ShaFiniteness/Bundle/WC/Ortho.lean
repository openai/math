module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Grade
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Additivity along orthogonal projections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Stage Obj

namespace Stage.Obj.Hom

variable {C : Stage} {X : C.Obj} {f : X ⟶ₒ X}

theorem projector_apply (hf : f*f = f) {x} (hx : x ∈ f.range) : f x = x := by
  obtain ⟨y,rfl⟩ := mem_range.mp hx
  rw [← mul_apply, hf]

theorem projector_map_eq (hf : f*f = f) {U} (h : U ≤ f.range) : f.map U = U :=
  le_antisymm (map_le.mpr fun _ hx => by rw [projector_apply hf (h hx)]; exact hx)
    (fun _ hx => mem_map.mpr ⟨_,hx,projector_apply hf (h hx)⟩)

theorem projector_disjoint (hf : f*f = f) : f.range ⊓ f.ker = ⊥ :=
  bot_unique fun _ hx =>
    (projector_apply hf hx.1).symm.trans hx.2

theorem projector_split (hf : f*f = f) {U} (h : f.Stable U) :
    U ⊓ f.ker ⊔ f.map U = U := by
  refine (sup_le inf_le_left h).antisymm ?_
  intro x hx
  have m := f.map_mem hx
  refine Cut.mem_sup.mpr ⟨x-f x, ⟨U.sub_mem hx (h m),?_⟩,_,m,sub_add_cancel ..⟩
  change f _ = 0
  rw [map_sub, ← mul_apply, hf, sub_self]

end Stage.Obj.Hom

namespace WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable {A : W.Bundle} {f : A.obj ⟶ₒ A.obj} {X Y : A.obj.Cut}

theorem Integral.deg_sup (h : A.Integral A f) (hf : f*f = f)
    (hx : X ≤ f.ker) (hy : Y ≤ f.range) :
    A.deg (X ⊔ Y) = A.deg X + A.deg Y := by
  have k : Y ⊓ f.ker = ⊥ :=
    bot_unique ((inf_le_inf hy le_rfl).trans (Hom.projector_disjoint hf).le)
  apply le_antisymm
  · have p := Integral.map h (X ⊔ Y)
    have mx : f.map X = ⊥ := bot_unique ((f.gc ..).mpr hx)
    rwa [sup_inf_assoc_of_le _ hx, k, sup_bot_eq, Hom.map_sup, mx,
      Hom.projector_map_eq hf hy, bot_sup_eq] at p
  · have p := A.supermod X Y
    have : X ⊓ Y = ⊥ :=
      bot_unique ((le_inf inf_le_right (inf_le_left.trans hx)).trans k.le)
    rwa [this, A.deg_bot, zero_add] at p

theorem Integral.deg_split (h : A.Integral A f) (hf : f*f = f)
    (hx : f.Stable X) :
    A.deg X = A.deg (X ⊓ f.ker) + A.deg (f.map X) := by
  rw [← h.deg_sup hf inf_le_right (f.map_le_range _), Hom.projector_split hf hx]

theorem Integral.price_split (h : A.Integral A f) (hf : f*f = f)
    (hx : A.Good X) (hs : f.Stable X) :
    A.price X = A.price (X ⊓ f.ker) + A.price (f.map X) := by
  have hr := h.rational
  apply price_eq
  rw [h.deg_split hf hs, (hx.inf hr.ker).price, (hr.map hx).price, WithBot.coe_add]

end WC.Bundle

namespace Ortho

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable {A : W.Bundle} {ι : Type*} [Fintype ι]
variable {p : ι → A.obj ⟶ₒ A.obj} (hp : Ortho p)
  (hint : ∀ i, A.Integral A (p i))
include hp hint

theorem deg_iSup {X : ι → A.obj.Cut} (hx : ∀ i, X i ≤ (p i).range) :
    A.deg (⨆ i, X i) = ∑ i, A.deg (X i) := by
  classical
  suffices ∀ s : Finset ι, A.deg (s.sup X) = ∑ i ∈ s, A.deg (X i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [A.deg_bot]
  | insert i s hi ih =>
    have hk : s.sup X ≤ (p i).ker := by
      refine Finset.sup_le fun j hj => (hx j).trans ?_
      rintro x he
      obtain ⟨y,rfl⟩ := Hom.mem_range.mp he
      rw [Hom.mem_ker, ← Hom.mul_apply, hp.mul (ne_of_mem_of_not_mem hj hi).symm, Hom.zero_apply]
    rw [Finset.sup_insert, sup_comm, (hint i).deg_sup (hp.sq i) hk (hx i), ih,
      Finset.sum_insert hi, add_comm]

theorem price_iSup {X : ι → A.obj.Cut} (hx : ∀ i, X i ≤ (p i).range)
    (hg : ∀ i, A.Good (X i)) :
    A.price (⨆ i, X i) = ∑ i, A.price (X i) := by
  apply WC.Bundle.price_eq
  rw [hp.deg_iSup hint hx]
  simp only [fun i => (hg i).price]
  exact (map_sum WithBot.addHom (fun i => A.price (X i)) _).symm

variable (h1 : ∑ i, p i = 1) {X : A.obj.Cut}
include h1

theorem deg_eq_sum (hs : ∀ i, (p i).Stable X) :
    A.deg X = ∑ i, A.deg ((p i).map X) := by
  rw [← hp.deg_iSup hint (fun i => (p i).map_le_range X), iSup_map h1 hs]

theorem price_eq_sum (hx : A.Good X) (hs : ∀ i, (p i).Stable X) :
    A.price X = ∑ i, A.price ((p i).map X) := by
  rw [← hp.price_iSup hint (fun i => (p i).map_le_range X)
    (fun i => (hint i).rational.map hx), iSup_map h1 hs]

theorem mass_eq_sum :
    A.mass = ∑ i, A.price (p i).range :=
  hp.price_eq_sum hint h1 A.good_top (fun _ => le_top)

end Ortho
end OAI.NumberTheory.ShaFiniteness

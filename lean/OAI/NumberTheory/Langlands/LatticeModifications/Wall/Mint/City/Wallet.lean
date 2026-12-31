module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chips

/-! # Supporting a wallet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

open Classical in
/-- In metered mode, free directions are horizontal.
Otherwise all directions are free. -/
def pocket (m : Prop) (i : C.Site) : Wallet i :=
  if m then i.Q.hor.range else ⊤

variable {m : Prop}

/-- Acceptable fee direction. -/
def Tender (i : C.Site) (d : i.Q.E) :=
  ∃ y : σ → ℝ, 0 ≤ y ∧ i.Q.Silver (i.Q.hor y - i.Q.v d)

def coins (m : Prop) (i : C.Site) (D : i.Q.Pixel) : Set i.Q.E :=
  {d | i.Q.extent d ⊆ D.set ∧ (m → Tender i d)}

/-- Wallet while working off D. -/
def purse (m : Prop) (i : C.Site) (D : i.Q.Pixel) : Wallet i :=
  pocket m i ⊔ Submodule.span ℝ (i.Q.v '' coins m i D)

lemma pocket_le (m : Prop) (i : C.Site) (D) : pocket m i ≤ purse m i D := le_sup_left

lemma coin_mem {D d} (h : d ∈ coins m i D) : i.Q.v d ∈ purse m i D :=
  SetLike.le_def.mp le_sup_right (Submodule.subset_span ⟨_,h,rfl⟩)

variable [Finite σ] [C.Flourishes]

namespace Road
variable (f : C.Road i j)

lemma hor (x) : f.vec (i.Q.hor x) = j.Q.hor x :=
  (f.ref.toMap.vec_hor x).trans (congrArg _ (f.ref.wd x))

lemma v (d) : j.Q.v (f.depth d) = f.vec (i.Q.v d) := f.hom.v _

lemma tender {d} (h : Tender i d) : Tender j (f.depth d) := by
  obtain ⟨y,a,s⟩ := h
  refine ⟨y,a,?_⟩
  rw [f.v,← f.hor,← map_sub]
  exact f.good.silver j.healthy s

lemma coin {D D' d} (l : f.pixel D ≤ D') (h : d ∈ coins m i D) :
    f.depth d ∈ coins m j D' := by
  refine ⟨?_,fun a => f.tender (h.2 a)⟩
  rw [f.extent_depth]
  exact (f.region_mono h.1).trans l

lemma pocket_pays : Pays f (pocket m i) (pocket m j) := by
  rw [pocket,pocket]
  split
  · rintro _ ⟨x,rfl⟩; exact ⟨_,(f.hor x).symm⟩
  · exact fun _ _ => trivial

lemma purse_pays {D D'} (l : f.pixel D ≤ D') :
    Pays f (purse m i D) (purse m j D') := by
  change purse m i D ≤ (purse m j D').comap f.vec
  refine sup_le (fun _ h => pocket_le _ _ _ (f.pocket_pays h)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨d,h,rfl⟩
  change f.vec _ ∈ purse m j D'
  rw [← f.v]
  exact coin_mem (f.coin l h)

end Road

lemma tender_of_pos {w : σ → ℝ} {d}
    (h : i.Q.H (i.Q.hor w - i.Q.v d) ∈ i.Q.gd.positive) :
    Tender i d := by
  let y := 0 ⊔ w
  refine ⟨y,le_sup_left,?_⟩
  change i.Q.Silver (i.Q.hor y - i.Q.desk.v d)
  refine ⟨by rw [map_sub,width_hor,width_v,sub_zero]; exact le_sup_left,?_,?_⟩
  · rw [map_sub,fee_hor,fee_v,zero_sub,neg_neg]
    exact (i.Q.costs.eff d).effective
  · rw [show y = (y-w)+w from (sub_add_cancel ..).symm,map_add,add_sub_assoc,map_add,H_hor]
    exact i.Q.gd.weak.add_mem (i.healthy.weak (sub_nonneg.mpr le_sup_right))
      (GD.positive_weak h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

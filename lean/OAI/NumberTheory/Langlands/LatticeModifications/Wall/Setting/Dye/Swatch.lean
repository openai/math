module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye

/-!
# Elementary dye manipulations
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace Setting.Dye

open Topology.Langlands
open Plaques Set MulOpposite

variable {R : Roster} {D : Setting R} {α : Type}
    {U V : Subgroup R.JAll} {O : Set R.JAll} {c : Set D.D}

lemma ok_one (δ) (h : D.plaques.Coin U O c) : (one δ c).Ok U O where
  disjoint ne := False.elim (ne (Subsingleton.elim _ _))
  coin _ := h
  total := by simpa [one,iUnion_const]

lemma reads_some {x y : D.Dye α} {j : R.JAll} {s}
    (mass : y.mass = x.mass + s)
    (cut : ∀ k, x.cut k = flood U ((op j⁻¹ • ·) ⁻¹' y.cut k)) :
    y.Reads j s some x U := by
  refine ⟨mass,fun k => ?_⟩; simpa using cut k

lemma reads_one {x y : D.Dye α}
    (mass : y.mass = x.mass) (cut : ∀ k, x.cut k = flood U (y.cut k)) :
    y.Reads 1 0 some x U :=
  reads_some (by simpa) fun k => by simpa using cut k

lemma Ok.child {x : D.Dye α}
    (ox : x.Ok U O) (co : IsCO U) (le : V ≤ U)
    (col : D.plaques.Colorable V (U \ V)) :
    ∃ y : D.Dye α, y.Ok V O ∧ y.Reads 1 0 some x U := by
  obtain ⟨c,hc,e⟩ := ox.total.exists_child co le col
  refine ⟨⟨x.mass,fun k => c ∩ x.cut k⟩, ⟨?_,?_,?_⟩, reads_one rfl ?_⟩
  · exact fun ne => (ox.disjoint ne).mono inter_subset_right inter_subset_right
  · exact fun k => hc.inter (D.plaques.sub (ox.coin k).small)
      (fun i hi => (ox.coin k).fixed i (le hi))
  · change D.plaques.Coin V O (⋃ k, c ∩ x.cut k)
    rw [← inter_iUnion,← e, inter_eq_self_of_subset_left (subset_flood U _)]
    exact hc
  · intro k
    have f := (ox.coin k).fixed
    apply Subset.antisymm _ (f.flood_sub inter_subset_right)
    intro d hd
    obtain ⟨i,hi,h⟩ : d ∈ flood U c := by rw [e]; exact mem_iUnion.mpr ⟨k,hd⟩
    exact ⟨i,hi,h,(f.memFD hi _).mpr hd⟩

def all : Bool → Option Unit := fun _ => some ()
def side (b : Bool) : Bool → Option Unit := fun k => if k = b then some () else none

lemma fork (δ) {c'} (d : Disjoint c c')
    (l : D.plaques.Coin U O c) (r : D.plaques.Coin U O c')
    (w : D.plaques.Coin U O (c ∪ c')) :
    ∃ y : D.Dye Bool, y.Ok U O ∧
      y.Reads 1 0 all (one δ (c ∪ c')) U ∧
      y.Reads 1 0 (side false) (one δ c) U ∧
      y.Reads 1 0 (side true) (one δ c') U := by
  let y : D.Dye Bool := ⟨δ,fun b => if b then c' else c⟩
  have e (b) (h : D.plaques.Coin U O b) : b = flood U b :=
    (subset_flood _ _).antisymm (h.fixed.flood_sub Subset.rfl)
  have eps : y.mass = δ + 0 := (add_zero _).symm
  have bool (f : Bool → Set D.D) : (⋃ b, f b) = f false ∪ f true := by ext; simp
  refine ⟨y,⟨?_,?_,?_⟩,⟨eps,?_⟩,⟨eps,?_⟩,⟨eps,?_⟩⟩
  · rintro (_|_) (_|_) ne
    · contradiction
    · exact d
    · exact d.symm
    · contradiction
  · rintro (_|_)
    · exact l
    · exact r
  · simpa [y,bool] using w
  · rintro ⟨⟩; simpa [one,y,all,bool] using e _ w
  · rintro ⟨⟩; simpa [one,y,side,bool] using e _ l
  · rintro ⟨⟩; simpa [one,y,side,bool] using e _ r

end Setting.Dye
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

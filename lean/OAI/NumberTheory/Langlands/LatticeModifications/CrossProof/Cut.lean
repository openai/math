module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Wing
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
import OAI.NumberTheory.Langlands.AG.Space.PointValues
import OAI.NumberTheory.Langlands.AG.DualGrassMass
import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-! # Cutting a wing -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "Paths" => pair p k [x, y] [y, x]

variable (t : Bool)

abbrev knife := pair.blot p k x y (fromSide y t)

lemma wing_image :
    Set.range (ptMap (showWing p k x y t)) = (knife p k x y t).zeroSet := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨K, _, _, _, _, a, rfl⟩ := pointPerfect p z
    rw [ptMap_point, QC.Sec.zeroSet_field]
    exact (wing_cuts p k x y t _).mapsTo (Set.mem_univ a)
  · intro z
    obtain ⟨K, _, _, _, _, a, rfl⟩ := pointPerfect p z
    rw [QC.Sec.zeroSet_field]
    intro ha
    obtain ⟨b, _, rfl⟩ := (wing_cuts p k x y t _).surjOn ha
    exact ⟨point b ⊥, ptMap_point ..⟩

variable [ChowBM k]

lemma wing_carries [CarrierAPI k] :
    Carries (showWing p k x y t) (knife p k x y t).zeroSet := by
  rw [← wing_image]
  exact wing_closed.carries

variable [Biv (Space k)] [Orientation k]

def slice : Op (showWing p k x y t) := eulerAt (knife p k x y t) _

def hue : A Paths := chern (line p k x y t) 1

section

variable [ChernAPI k]

private lemma hom_chern {X : Space k} {L : Bund X} {M : QC X}
    (hl : L.obj.HasRank 1) (hm : M.HasRank 1) :
    chern (QC.homObj L M) 1 = chern M 1 - chern L.obj 1 := by
  have hd := hl.dual
  rw [← chern_iso (hd.tensor hm).isBundle (QC.dualTensorIso ..), sub_eq_neg_add,
    ← chern_dual_one L hl]
  exact c1_mul ⟨_, hd⟩ ⟨_, hm⟩

lemma hue_sign (hy : y.rank = 1) :
    hue p k x y t = if y.down then chern (pair.page p k x y t) 1 else
      -chern (pair.page p k x y t) 1 := by
  unfold hue line
  split
  · rfl
  · exact chern_dual_one _ (hy ▸ pair.page_rank ..)

lemma bottle_chern (hy : y.rank = 1) :
    chern (pair.bottle p k x y (fromSide y t)) 1 = hue p k x y t - hue p k x y (!t) := by
  unfold pair.bottle
  rw [hom_chern k (L := pair.pageBund p k x y (fromSide y t))
    (M := pair.page p k x y _) (hy ▸ pair.page_rank ..) (hy ▸ pair.page_rank ..), hue_sign _ _ _ _ _ hy,
    hue_sign _ _ _ _ _ hy]
  simp only [fromSide]
  cases y.down <;> simp
  exact sub_eq_neg_add ..

end

variable [CarrierAPI k] [CycleAPI k] [FlatAPI k] [EulerAPI k]

lemma slice_post [ChernAPI k] (hy : y.rank = 1) :
    (slice p k x y t).post _ (Category.comp_id _) = hue p k x y t - hue p k x y (!t) :=
  (eulerAt_top (pair.bottle_rank _ _ _ _ _ hy) _ (wing_carries ..)
    (Set.Subset.refl _)).trans (bottle_chern _ _ _ _ _ hy)

lemma slice_degree (hy : y.rank = 1) : (slice p k x y t).HasDegree 1 :=
  eulerAt_degree (pair.bottle_rank _ _ _ _ _ hy) _ (wing_carries ..) (Set.Subset.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

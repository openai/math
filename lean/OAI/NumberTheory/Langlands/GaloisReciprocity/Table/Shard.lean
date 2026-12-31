module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Series
import OAI.NumberTheory.Langlands.RankLimit.RankLimitComplete

/-!
# Probability-scale zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology Zoom

/-- Zoom with factor one. -/
def ordinary : Zoom := ⟨fun _ => 1,Eventually.of_forall fun _ => zero_le_one⟩

abbrev Shard (P : ℕ → Palette) := ordinary.View fun i => (P i).Single

namespace Shard

variable {P : ℕ → Palette}

abbrev view : ((i : ℕ) → (P i).Single) → Shard P := ordinary.see

lemma top : Zoom.Weighs (⊤ : Shard P) 1 := by
  refine (Zoom.weighs_iff (fun i => (⊤ : (P i).Single))).mpr ?_
  simp only [ordinary,Palette.rk_top_one,one_mul]
  exact tendsto_const_nhds

lemma modest (x : Shard P) : Modest x :=
  top.modest.mono le_top

instance : Ranked (Shard P) where
  rk := mass
  rk_strictMono := fun _ _ h => mass_lt (modest _) h
  rk_sup_add_rk_inf _ _ := mass_sup_add (modest _) (modest _)

lemma rk_top : rk (⊤ : Shard P) = 1 := top.mass_eq

lemma weighs (x : Shard P) : Weighs x (rk x) := (modest x).mass

def lim : RankLimit UFrame.omega (fun i => (P i).Single) (fun _ => 1) (Shard P) where
  toBoundedLatticeHom := ordinary.seeHom
  nonneg := ordinary.mn
  tendsto_rk' x := weighs _ x rfl

instance : RankCC (Shard P) :=
  lim.rankCC_of_ci ordinary.exists_rep

instance : CompleteLattice (Shard P) := Ranked.completeLattice _

instance : CutOK (Shard P) where
  rk_bot := mass_bot

instance : Nontrivial (Shard P) := by
  refine ⟨⊥,⊤,fun e => ?_⟩
  exact zero_ne_one (rk_bot.symm.trans ((congrArg rk e).trans rk_top))

lemma tendsto {x} {X : Shard P} (h : ordinary.see x = X) :
    Tendsto (fun i => rk (x i)) late (𝓝 (rk X)) := by
  simpa only [ordinary,one_mul] using weighs X x h

lemma mass_tendsto (x : (i : ℕ) → (P i).Single) :
    Tendsto (fun i => rk (x i)) late (𝓝 (rk (ordinary.see x))) := tendsto rfl

lemma rank_beam {Q : ℕ → Palette} (f : ∀ i, Beam (P i).Single (Q i).Single)
    (x : Shard P) : rk (ordinary.beam f x) = rk x :=
  ((weighs_beam f).mpr (weighs x)).mass_eq

lemma eq_iff {x y : (i : ℕ) → (P i).Single} :
    ordinary.see x = ordinary.see y ↔
      Tendsto (fun i => rdist (x i) (y i)) late (𝓝 0) := by
  simp [see_eq,Null,ordinary]

/-- Constant-sequence embedding. -/
def still (P : Palette) : Beam P.Single (Shard fun _ => P) where
  toFun x := view (fun _ => x)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  rank' _ := tendsto_nhds_unique (mass_tendsto _) tendsto_const_nhds

end Shard

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

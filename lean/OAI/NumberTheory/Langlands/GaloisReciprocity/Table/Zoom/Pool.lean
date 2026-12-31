module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Zoom.Mass
public import OAI.NumberTheory.Langlands.RankLimit
public import OAI.NumberTheory.Langlands.RankedInterval
import OAI.NumberTheory.Langlands.RankLimit.RankLimitComplete

/-!
# Finite mass intervals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology
namespace Zoom
variable {z : Zoom} {L : ℕ → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)]

variable (v : z.View L) [h : Modest v]

instance : Ranked (Set.Iic v) where
  rk x := mass x.val
  rk_strictMono := fun _ y lt => mass_lt (h.mono y.2) lt
  rk_sup_add_rk_inf x y := mass_sup_add (h.mono x.2) (h.mono y.2)

lemma weighs_rk (x : Set.Iic v) : Weighs x.val (rk x) :=
  (h.mono x.2).mass

section limit
variable (t : ∀ i, L i) (ht : z.see t = v)

abbrev PoolFrame (t : ∀ i, L i) (i) := RankIcc (bot_le (a:=t i))

def poolLimit (ht : z.see t = v) :
    RankLimit UFrame.omega (PoolFrame t) z.m (Set.Iic v) where
  toFun x := ⟨z.see (fun i => (x i).val), ht ▸ z.monotone (fun i => (x i).upper)⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := Subtype.ext ht
  map_bot' := rfl
  nonneg := z.mn
  tendsto_rk' x := by
    simp only [RankIcc.rk_eq,rk_bot,sub_zero]
    exact weighs_rk v _ _ rfl

@[simp] lemma coe_poolLimit (x) :
    (poolLimit v t ht x).val = z.see (fun i => (x i).val) := rfl

lemma surjective_poolLimit : Function.Surjective (poolLimit v t ht) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl,hy⟩ := z.rep_le (show x ≤ z.see t by rw [ht]; exact hx)
  exact ⟨fun i => ⟨y i,bot_le,hy i⟩, rfl⟩

end limit

instance : RankCC (Set.Iic v) := by
  obtain ⟨t,ht⟩ := z.exists_rep v
  exact (poolLimit v t ht).rankCC_of_ci (surjective_poolLimit v t ht)

instance : CompleteLattice (Set.Iic v) := Ranked.completeLattice _

instance : CutOK (Set.Iic v) where
  rk_bot := mass_bot

end Zoom

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

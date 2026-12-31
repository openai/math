module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.WT
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Rank algebra for signed solutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {p q : Slice X} {f : Mor X Y}

def solution (T : WireSys N) (p : Slice X) (f : Mor X Y) : T.pred X :=
  T.map p.proj ⊤ ⊓ T.pre f ⊥

structure Solves (T : WireSys N) (p : Slice X) (f : Mor X Y) (q : Slice X) : Prop where
  split : q.Split
  exact : T.map q.up ⊤ = solution T p f

/-- The obstruction arrow. Only p's projector matters. -/
def obs (p q : Slice X) : Mor X X :=
  p.proj ≫ₐ (aid X - q.proj) ≫ₐ p.proj

theorem down_onto (T : WireSys N) (hp : p.Split) : T.map p.down ⊤ = ⊤ := by
  apply top_unique
  calc
    _ = T.map p.down (T.map p.up ⊤) := by rw [← T.map_seq, hp, T.map_aid]
    _ ≤ _ := T.map_mono _ le_top

theorem range_proj (T : WireSys N) (hp : p.Split) :
    T.map p.proj ⊤ = T.map p.up ⊤ := by
  rw [Slice.proj, T.map_seq, down_onto T hp]

omit [Tensor N] in
theorem up_fix (hp : p.Split) : p.up ≫ₐ p.proj = p.up := by
  rw [Slice.proj, ← Mor.seq_assoc, hp, Mor.aid_seq]

omit [Tensor N] in
theorem sq_proj (hp : p.Split) : p.proj ≫ₐ p.proj = p.proj := by
  change (p.down ≫ₐ p.up) ≫ₐ p.proj = _
  rw [Mor.seq_assoc, up_fix hp]
  rfl

theorem up_rank (T : WireSys N) (hp : p.Split) :
    rk (T.map p.up ⊤) = T.mass p.v := by
  have i : T.pre p.up ⊥ = ⊥ := by
    apply bot_unique
    calc
      _ ≤ T.pre p.up (T.pre p.down ⊥) := T.pre_mono _ bot_le
      _ = ⊥ := by rw [← T.pre_seq, hp, T.pre_aid]
  rw [T.rk_map_eq_sub, top_inf_eq, i, T.rk_bot, sub_zero]
  rfl

theorem rank_solution (T : WireSys N) (hp : p.Split) (hf : p.proj ≫ₐ f = f) :
    rk (solution T p f) = T.mass p.v - (weight T).cost f := by
  have h := T.rk_map_eq_sub f (T.map p.proj ⊤)
  rw [← T.map_seq, hf] at h
  change _ = _ - rk (solution T p f) at h
  rw [range_proj T hp, up_rank T hp] at h
  rw [weight]
  dsimp only
  rw [h, sub_sub_cancel]

namespace Solves

variable (h : Solves T p f q)

include h

theorem size (hp : p.Split) (hf : p.proj ≫ₐ f = f) :
    T.mass q.v = T.mass p.v - (weight T).cost f := by
  rw [← up_rank T h.split, h.exact, rank_solution T hp hf]

theorem cycle (ht : (weight T).Strict) : q.up ≫ₐ f = 0 := by
  apply detects_seq ht
  rw [h.exact]
  exact inf_le_right


theorem qp (ht : (weight T).Strict) (hp : p.Split) : q.up ≫ₐ p.proj = q.up := by
  have z : q.up ≫ₐ (p.proj - aid X) = 0 := by
    apply detects_seq ht
    rw [h.exact, solution]
    apply inf_le_left.trans
    rw [← T.map_le_iff, ← T.map_seq, Mor.seq_sub, sq_proj hp, Mor.seq_aid, sub_self, T.map_zero]
  rwa [Mor.seq_sub, Mor.seq_aid, sub_eq_zero] at z

end Solves

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.SliceRank
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# The obstruction projector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {p q : Slice X} {f : Mor X Y}

namespace Solves

variable (h : Solves T p f q) (ht : (weight T).Strict) (hp : p.Split)

include h ht hp

theorem qqp : q.proj ≫ₐ p.proj = q.proj := by
  change (q.down ≫ₐ q.up) ≫ₐ p.proj = _
  rw [Mor.seq_assoc, h.qp ht hp]
  rfl

theorem obs_eq :
    obs p q = p.proj ≫ₐ (aid X - q.proj) := by
  rw [obs, Mor.sub_seq, Mor.aid_seq, h.qqp ht hp, Mor.seq_sub, Mor.seq_sub,
    sq_proj hp, Mor.seq_aid]

theorem obs_idem : obs p q ≫ₐ obs p q = obs p q := by
  rw [h.obs_eq ht hp, Mor.seq_assoc, ← Mor.seq_assoc (aid X - _), Mor.sub_seq, Mor.aid_seq,
    h.qqp ht hp, Mor.sub_seq]
  have z : q.proj ≫ₐ (aid X - q.proj) = 0 := by
    rw [Mor.seq_sub, Mor.seq_aid, sq_proj h.split, sub_self]
  rw [z, sub_zero, ← Mor.seq_assoc, sq_proj hp]

theorem obs_seq (hf : p.proj ≫ₐ f = f) : obs p q ≫ₐ f = f := by
  rw [h.obs_eq ht hp, Mor.seq_assoc, Mor.sub_seq, Mor.aid_seq]
  have z : q.proj ≫ₐ f = 0 := by rw [Slice.proj, Mor.seq_assoc, h.cycle ht]; simp
  rw [z, sub_zero, hf]


theorem obs_null (hf : p.proj ≫ₐ f = f) : T.pre (obs p q) ⊥ = T.pre f ⊥ := by
  apply le_antisymm
  · calc
      _ ≤ T.pre (obs p q) (T.pre f ⊥) := T.pre_mono _ bot_le
      _ = _ := by rw [← T.pre_seq, h.obs_seq ht hp hf]
  · rw [h.obs_eq ht hp, T.pre_seq, ← T.map_le_iff]
    have u : T.map p.proj (T.pre f ⊥) ≤ T.map q.up ⊤ := by
      rw [h.exact]
      refine le_inf (T.map_mono _ le_top) ?_
      rw [T.map_le_iff, ← T.pre_seq, hf]
    apply u.trans
    rw [← T.map_le_iff, ← T.map_seq, Mor.seq_sub, Mor.seq_aid, up_fix h.split, sub_self,
      T.map_zero]

end Solves

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric

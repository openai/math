module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.SliceRank
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.ViewSlice
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.MapFlat

/-!
# Kernel of the observation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {m : Mill K Badge} (g : Chart m H) (c : Cell Badge)
  {P : Ac.{0}} [Tensor P]

theorem map_obs (γ : TFun N P) :
    γ.map (obs (g.col c) (g.signed c)) =
      obs ((g.map γ).col c) ((g.map γ).signed c) := by
  unfold obs
  rw [γ.map_seq, γ.map_seq, γ.map_sub, γ.map_aid, g.proj_col_map]
  erw [γ.map_seq]
  rfl

omit [Tensor N] in
private theorem cob_expr (p q : Slice X) (hp : p.Split) :
    (p.down ≫ₐ (aid _ - (p.up ≫ₐ q.down) ≫ₐ q.up ≫ₐ p.down)) ≫ₐ p.up =
      obs p q := by
  rw [obs, Mor.sub_seq, Mor.seq_sub, Mor.seq_sub, Mor.sub_seq,
    Mor.aid_seq, Mor.seq_aid, sq_proj hp]
  simp only [Slice.proj, Mor.seq_assoc]

theorem cob_up (hs : (g.col c).Split) :
    g.cob c ≫ₐ (g.col c).up = obs (g.col c) (g.signed c) :=
  cob_expr _ _ hs

theorem view_cob {D : Ac} [Abel D] (F : AF N D) (hs : (g.col c).Split) :
    (F.map (g.cob c)).ker = (F.map (obs (g.col c) (g.signed c))).ker := by
  refine same_kernel F _ _ (g.col c).up (g.col c).down (cob_up g c hs) ?_
  erw [← cob_up g c hs, Mor.seq_assoc, hs, Mor.seq_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric

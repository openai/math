module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Tools for shade
Rectangle argument as in `Lamp/Free`, without powering hypothesis.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

section
  variable {B : Bench} {p : Lamp B} {X Y : B.N}
  private theorem factor (h : p.Bright) {U : p.Cut X} (hu : p.Free U)
      {f g : Mor (p.eval Y) (p.eval Y)} (e : f.range ≤ g.range) :
      (p.eye.active.wl X f).push (p.wr U Y) ≤ (p.eye.active.wl X g).push (p.wr U Y) := by
    obtain ⟨t, rfl⟩ := h.rich.factor f g e
    rw [Active.wl_seq, Mor.seq_push]
    apply Mor.push_mono
    obtain ⟨r,hr,ht⟩ := p.eye.store.exists_tiny (p.eye.map t)
    obtain ⟨u,rfl,hu'⟩ := hu _ (B.S.bank_top.sdiff hr)
    rw [h.wr_range, ← Mor.range_seq,
      ((p.eye.supports_map hu').commute ht disjoint_sdiff_self_left).eq, Mor.range_seq]
    exact Mor.push_le_range ..
end

public theorem shadeTools : ShadeTools := by
  refine { cover := fun hp => hp.rich.range
           wr_range := fun hp => hp.bright.wr_range_map
           wr_mono := fun hp => hp.bright.wr_mono
           wr_deep := fun hp X Y => ?_
           wr_scalar := fun hp a ha X U Y => ?_
           wr_bot := fun hp => hp.bright.wr_bot
           rectangle_cover := ?_ }
  · rw [Lamp.deep, Lamp.deep, hp.bright.wr_range, hp.wr]
  · exact (hp.bright.wr_push U _ Y).trans
      (congrArg (fun f => Mor.push f _) (ha X Y).symm)
  · intro B p hp X Y U hu f
    have hr := hp.rich.range (p.eye.map f).range
    rw [Lamp.rectangle, dite_eq_left hr, Bench.Eye.map_wl, Bench.Eye.map_wl]
    exact le_antisymm (factor hp.bright hu hr.choose_spec.le) (factor hp.bright hu hr.choose_spec.ge)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

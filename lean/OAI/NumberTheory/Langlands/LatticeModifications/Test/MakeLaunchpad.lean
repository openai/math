module
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Launchpad
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Relief.Imprint

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory DG Relief

set_option backward.isDefEq.lazyProjDelta false

set_option backward.isDefEq.respectTransparency.types false in
/-- Lift packet transitions by imprint. -/
theorem launch [PushLaw] [MoritaLaw] {ι : Type} (S : Test ι) : Nonempty S.Launchpad := by
  choose a h using fun m : S.Push => writes_core m
  let i (m : S.Push) : m.move.Avatar m.core.T := (h m).tgt.iso
  choose f hf using fun (m n : S.Push) (α : m.move.f ⟶ n.move.f) =>
    writes (h m).tgt (h n).tgt α
  refine ⟨{
    map {m n} := f m n
    comp := fun α β => (hf _ _ (α ≫ β)).unique ((hf _ _ α).comp (hf _ _ β))
    gen m := (i m).onPackets
    app := ?_
    value := ?_
    unit m := (h m).iso
  }⟩
  · intro m n α x
    -- Read enhanced square on packets
    have := congrArg (fun u => atV u x) (hf m n α).comm
    rw [atV_comp, atV_preMap, atV_comp, atV_postMap, lin.atV_map2] at this
    rw [← embed_map]
    exact this
  · intro m n α p
    have t := (h m).comp (hf m n α)
    rw [p] at t
    exact t.unique (h n)

end OAI.NumberTheory.Langlands.LatticeModifications.Test

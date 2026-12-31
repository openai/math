module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.HasOrbitExt.OrbitExt
public import OAI.NumberTheory.Langlands.WireSys.OrbitTag
public import OAI.NumberTheory.Langlands.CocycleBasic
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb

/-!
# Orbit extension via a regular label

Two embeddings agreeing on invariants are shifts of each other. Indeed
they then agree on the edge of the regular label, hence differ there by a
shift; after correcting, they must then agree on the generated system,
which is everything by tagging.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

attribute [local instance 90] polishSpace_of_lc
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C}
  [S.Complete] [S.Independent] {X : C}
  {G : Type*} [Group G] [MeasurableSpace G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [BorelSpace G]

namespace RightAct.Covariant

variable {a : S.RightAct G} {m : S.Label X G}

omit [S.Complete] [S.Independent] [CompactSpace G] [T2Space G] in
private theorem move (h : a.Covariant m) (g : G) :
    (a.act g).label m = m.shift g⁻¹ :=
  Meter.ext fun D hD => (h.cell g D).trans (Meter.cell_map _ hD).symm

theorem edge_fixed (h : a.Covariant m) :
    (a.fix Set.univ).HasLabel m.edge := by
  intro D g _
  change ((a.act g).label m.edge).cell D = _
  rw [Emb.label_edge, move h, Meter.edge, Meter.cross_shift]

theorem hasOrbitExt [T.Complete] [T.Independent] (h : a.Covariant m)
    (ha : a.IsContinuous) : a.HasOrbitExt T := by
  intro e f he
  have hme : e.label m.edge = f.label m.edge :=
    (e.eqLocus_hasLabel ..).mp (h.edge_fixed.mono he)
  have sf : T.Splits X (e.label m.edge) (f.label m) := hme.trans (f.label_edge m)
  have hx : 0 < T.mass X := (f.mass_eq X) ▸ h.pos
  obtain ⟨g,hg⟩ := sf.exists_shift (show T.Splits X _ _ from e.label_edge m) hx
  let k := f.comp (a.act g⁻¹)
  have hm : (e.eqLocus k).HasLabel m := by
    rw [Emb.eqLocus_hasLabel]
    unfold k
    rw [Emb.comp_label]
    rw [move h, inv_inv, ← hg]
    exact (Meter.push_shift ..).symm
  have hf : a.fix Set.univ ≤ e.eqLocus k := by
    intro Y p hp
    change e p = f ((a.act g⁻¹) p)
    rw [hp g⁻¹ trivial]
    exact he hp
  have ht := ha.regular_generate h hm (e.attainClosed_eqLocus k) hf
  refine ⟨g⁻¹, Emb.ext fun p => Eq.symm ?_⟩
  change (e.eqLocus k).mem _
  rw [ht]
  trivial

end RightAct.Covariant

namespace SubRightAct

omit [S.Complete] in
theorem RegularLabel.edge_fixed {a : S.SubRightAct G} [a.sub.sys.Complete]
    {m : S.Label X G} (h : a.RegularLabel m) :
    (a.fix Set.univ).HasLabel m.edge := by
  obtain ⟨m, rfl⟩ := h.hasLabel.exists_lift
  rw [← Emb.label_edge]
  exact fun D => ⟨_, ((regularLabel_iff _).mp h).edge_fixed D, rfl⟩

end SubRightAct

end OAI.NumberTheory.Langlands.WireSys

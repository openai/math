module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.VitrineRank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Recognition
public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich
public import OAI.NumberTheory.Langlands.WireSquare.ModelTI
public import OAI.NumberTheory.Langlands.ModelProperties
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT

/-!
# Viewer recognition; and uniqueness at rank

Rank-year comparisons on demand, not needed as choices to share
coefficients between Year station occurrences.

Assumptions for the recognition and comparison results:
`HasDenseExtensions`, `HasWireExtensions`, `Reamp`
(activated when closing).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open ArithmeticShtukas.Vitrine WireSys

variable {K : Ac.{0}} [Tensor K]

theorem compare_models [HasWireExtensions.{0}] {S : WireSys K} (n m : S.Model) :
    ∃ s : WireSquare n.wire m.wire,
      s.cut.comp n.cut = m.cut ∧ s.emb.IsEquiv := by
  obtain ⟨s,hs⟩ := n.lift m.cut
  refine ⟨s,hs,s.isEquiv n.dense m.dense ?_⟩
  intro X y
  obtain ⟨x,rfl⟩ := m.surjective y
  rw [← hs]
  exact ⟨n.cut x,rfl⟩

namespace Armor

variable (a : Armor) (v : a.View)

theorem dense_after (F : TFun K a.B.N)
    (h : ∀ r : ℝ, 0 ≤ r → ∃ X, a.B.rank (F X) = r) :
    (F.toAF.seq (a.eye v).eval).SubquotDense := by
  intro T
  obtain ⟨Y,g,hg⟩ := (a.backlit v).cover T
  obtain ⟨X,hX⟩ := h _ (a.B.rank_nonneg Y)
  obtain ⟨i⟩ := a.B.iso hX
  let j := (a.eye v).view.iso i
  exact ⟨X,_,j.inv,g,j.inv_monic,hg⟩

theorem dense : (a.eye v).eval.SubquotDense :=
  a.dense_after v (.id _) a.B.has_rank

end Armor

namespace Couture.RankDress

variable {Ω : Store.{0}} {B : ChartBook Ω}
    {S : WireSys K} {M : PackOn B K} (d : RankDress S M)

theorem fid : Fid.Rich (d.armor.socket ()).H :=
  { split := d.sound.split
    attains := by
      intro r hr
      obtain ⟨X,h⟩ := d.armor.B.has_rank r hr
      refine ⟨_, ((d.armor.eye ()).len_eval X).trans ?_⟩
      rw [d.armor.scale, one_mul, h]
    iso := d.sound.rich }

theorem linear_model : QLinear d.m.cat :=
  letI := d.linear
  TFun.qLinear_target d.lens

theorem dense : (d.expand.toAF.seq (d.armor.eye ()).eval).SubquotDense :=
  d.armor.dense_after () d.expand fun r hr => by
    obtain ⟨X,h⟩ := d.armor.B.has_rank r hr
    exact ⟨X,h⟩

theorem compare_year [HasDenseExtensions.{0}] [Reamp.{0}] (f : RankDress S M) :
    Nonempty (Recognition (p := d.port) (q := f.port) (d.direct_full.lift f.direct)) :=
  Recognition.of_slots d.direct_full f.direct_full d.dense f.dense
    ((d.armor.w ()).trans (f.armor.w ()).symm)

theorem compare_model [HasWireExtensions.{0}] (m : S.Model) :
    ∃ s : WireSquare d.m.wire m.wire,
      s.cut.comp d.m.cut = m.cut ∧ s.emb.IsEquiv :=
  compare_models _ _

theorem unique_model {m : S.Model} {s t : WireSquare d.m.wire m.wire}
    (hs : s.cut.comp d.m.cut = m.cut)
    (ht : t.cut.comp d.m.cut = m.cut) :
    ∃! i, s.Agrees t i := by
  have h : s.cut = t.cut := by
    apply Emb.ext
    intro X x
    obtain ⟨y,rfl⟩ := d.m.surjective x
    change (s.cut.comp d.m.cut) y = (t.cut.comp d.m.cut) y
    rw [hs,ht]
  obtain ⟨i,hi⟩ := WireSquare.exists_ti d.m.dense h
  refine ⟨i,hi,fun j hj => ?_⟩
  have : j.toAI = i.toAI := by
    refine d.m.dense.ai_ext s.scales.exact t.scales.exact ?_
    intro X
    apply IsoA.ext
    exact (t.iso.app X).hom_monic.cancel.mp ((hj X).trans (hi X).symm)
  exact TI.ext fun X => congrArg (fun a => (a.app X).hom) this

end Couture.RankDress

end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Langlands.WireSys.Sub.Panel
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-! Right actions on panels above action on wires. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub.Panel

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {U V : R.wires.Sub} {c d : Bool}
  (P : Panel U V c d)
  {G : Type*} [Monoid G] (a : V.sys.RightAct G)

theorem exists_action [BasedLiftAPI d] [BasedUniqueAPI]
    (hf : ∀ g, (a.act g).comp (inclusion P.inc.le) = inclusion P.inc.le)
    (hd : ∀ g ⦃X⦄ (q : V.sys.pred X), V.arithModel.d (a.act g q) = V.arithModel.d q) :
    ∃ b : P.sys.RightAct G, ∀ g, P.Lifts P (a.act g) (b.act g) := by
  choose f hf using fun g => (P.exists_lift P _ (hf g) (hd g) le_rfl).imp fun _ h => h.left
  refine ⟨⟨f, P.unique P (hf 1) ?_, fun g h => P.unique P (hf _) ?_⟩, hf⟩
  · rw [a.act_one]; exact fun _ _ => rfl
  · rw [a.act_mul]
    intro X p
    exact (congrArg (f h).app (hf g p)).trans (hf h _)

variable {a} {b : P.sys.RightAct G}

theorem continuous_action [TopologicalSpace G] (ha : a.IsContinuous)
    (hb : ∀ g, P.Lifts P (a.act g) (b.act g)) :
    b.IsContinuous := by
  intro Y y
  obtain ⟨X,Z,i,p,e⟩ := P.expose Y
  obtain ⟨q,hq⟩ := P.spot_surjective (P.sys.map i (P.sys.pre p y))
  refine ((P.sys.continuous_map p).comp
    ((P.sys.continuous_pre i).comp
      (P.spot.toEmb.continuous.comp (ha q)))).congr ?_
  intro g
  change P.sys.map p (P.sys.pre i (P.spot (a.act g q))) = _
  rw [← hb g q, hq, ← (b.act g).app_pre, ← (b.act g).app_map, e]

theorem range_fix {s : Set G}
    (hb : ∀ g, P.Lifts P (a.act g) (b.act g))
    (ha : (inclusion P.inc.le).range = a.fix s) :
    P.emb.range = b.fix s := by
  have e {X} (q : V.sys.pred X) :
      P.emb.range.mem (P.spot q) ↔ (b.fix s).mem (P.spot q) := by
    rw [P.spot_range, ha]
    exact ⟨fun h g hg => (hb g q).trans (congrArg P.spot.app (h g hg)),
      fun h g hg => P.spot.injective ((hb g q).symm.trans (h g hg))⟩
  exact le_antisymm (P.sub_le fun _ q => (e q).mp) (P.sub_le fun _ q => (e q).mpr)

end OAI.NumberTheory.Langlands.WireSys.Sub.Panel

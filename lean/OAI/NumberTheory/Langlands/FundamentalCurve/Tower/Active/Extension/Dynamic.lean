module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveFront
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreFixed
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Dynamics on active extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

namespace Extension

variable {e} {S : WireSys B.R.N} (E : e.Extension S)

structure Dynamic (a : S.RightAct T.Z) : Prop where
  core {X : B.R.N} (p : S.pred X) : e.tower.sample.Core (e.F.bundle X) (E.model.cut p)
  act {X : B.R.N} (p : S.pred X) (z : T.Z) :
    E.model.cut (a.act z p) = e.tower.sample.act (e.F.bundle X) z (E.model.cut p)

structure CapturesClear : Prop where
  out {X : B.R.N} (p : S.pred X) : (e.F.bundle X).Clear (E.model.cut p) → E.extend.range.mem p

namespace Dynamic

variable {E} {a : S.RightAct T.Z} (ha : E.Dynamic a)
include ha

theorem invariant : E.Invariant where
  core := ha.core
  act p z := ⟨_,ha.act p z⟩

theorem on_extend [e.Here] (p : (T.prod J).pred X) (z : T.Z) :
    a.act z (E.extend p) = E.extend (T.actAt y z p) := by
  apply E.model.cut_injective
  rw [ha.act, E.extends_cut, E.extends_cut, Here.act]

theorem stable [e.Here] : a.Stable E.extend.range := by
  rintro z X _ ⟨p,rfl⟩
  exact ⟨_,(ha.on_extend p z).symm⟩

theorem extend_fix [e.Here] (p : (T.prod J).pred X) :
    (a.fix Set.univ).mem (E.extend p) ↔ (T.const y).mem p := by
  simp only [RightAct.mem_fix, ha.on_extend, E.extend.app_inj, T.mem_const, Set.mem_univ,
    forall_true_left]


variable [e.Valid] [e.tower.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

theorem clear_fix (p : S.pred X) (hp : (e.F.bundle X).Clear (E.model.cut p)) :
    (a.fix Set.univ).mem p := by
  intro z _
  rw [← E.model.cut_inj, ha.act]
  exact (Level.full (T := e.tower)).sample_action.act_clear (e.neutral_bundle X) hp _

open Filter Topology

theorem compact_fix (p : S.pred X)
    (h : ∃ K, IsCompact K ∧ ∀ z, a.act z p ∈ K) : (a.fix Set.univ).mem p := by
  obtain ⟨K,hK,h⟩ := h
  let z (n : ℕ) : T.Z := (Multiplicative.ofAdd (-(n:ℝ)),1)
  obtain ⟨q,-,φ,m,t⟩ := hK.tendsto_subseq (fun n => h (z n))
  have neg : Tendsto (fun n => (z (φ n)).1.toAdd) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp m.tendsto_atTop)
  have st : Tendsto (fun n => E.model.cut (a.act (z (φ n)) p)) atTop (𝓝 (E.model.cut q)) :=
    (E.emb.continuous.tendsto q).comp t
  simp only [ha.act] at st
  exact ha.clear_fix p ((Level.full (T := e.tower)).sample_action.clear_of_limit
    (z := fun n => z (φ n)) (ha.core p) neg st)

end Dynamic
end Extension
end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

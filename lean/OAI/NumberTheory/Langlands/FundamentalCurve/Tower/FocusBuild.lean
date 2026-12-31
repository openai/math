module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Focus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLStructure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.MarkForward

/-!
# Lenses realize their markings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
variable {L : J → T.Level} {e : Venue (T.stages L).sys} {w : ℝ}

section
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [TapeMap.PhaseAPI] [HaveTiltTrick] [HaveCanSpec] [PersistenceAPI]

theorem lens_focus (d : T.DLStructure) (he : Lens L y e) (A : Mark (L y)) :
    Focus A e := by
  have := he.base
  have hm := matches_set he.strong he.preserves A.tape.uses
  have ht := TapeMap.TapeAPI.valid_map hm A.valid.tape
  have hl := TapeMap.LabelAPI.map hm A.valid.tape A.valid.label
  have ker {w : ℝ} (hw : 0 ≤ w) (f : Profile (L y).K) :
      ∃ q : (T.stages L).sys.pred (A.wire hw),
        T.enter y (A.label.kernel w f) = q.val ∧
        e.cut q = (e.lifted A.label).source.ker w f := by
    have h := A.valid.mem_kernel hw f
    let p : T.unary.pred (A.wire hw) := ⟨_, (d.stages L).available y h⟩
    let q : (T.stages L).sys.pred (A.wire hw) :=
      ⟨_, ((d.stages L).axis y p).mpr h⟩
    exact ⟨q,T.enter_incl y p,(he.axis p q rfl).trans (hl.kernel _ _).symm⟩
  exact {
    toLens := he
    kernel := ker
    medium := {
      neutral := he.toValid.neutral
      core := he.horizontal
      stable := by
        intro X p z
        obtain ⟨z,rfl⟩ := (L y).focus_projection_surj z
        exact ⟨(stageAct L).act (T.here y z) p,he.equivariant z p _ rfl⟩
      tape_valid := ht
      label_valid := hl.valid
      good := A.valid.forward_good he.strong he.preserves
      kernel := fun hw f => by
        obtain ⟨q,-,hq⟩ := ker hw f
        exact ⟨q,hq⟩
    }
  }

end

variable [SecondCountableTopology T.K] [LevelSourceAPI]

namespace Active

variable (r : T.Active y) [r.Valid]

private theorem stage_horiz (h : r.DLRealization) (M : T.Level) (p : (T.prod J).pred X)
    (hp : (T.stage y M).mem p) :
    (M.forward r.base r.m).Core _ (r.cut p) := by
  have : (T.map r.base r.m).Valid := h.tower_valid
  have hc := ((M.map r.base r.m).mem_iff_core (r.onWire p)).mp ((h.stage M p).mpr hp)
  cases M <;> exact hc

private theorem stage_act (h : r.DLRealization) (M : T.Level) (p : (T.prod J).pred X)
    (hp : (T.stage y M).mem p) (z : T.Z) :
    r.cut (T.actAt y z p) =
      (M.forward r.base r.m).act _ (TimeGroup.map M.proj z) (r.cut p) := by
  have : (T.map r.base r.m).Valid := h.tower_valid
  have hc := (h.equivariance M z p hp).symm.trans ((M.map r.base r.m).eval_eq_act ..)
  cases M <;> exact hc

theorem lens (d : T.DLStructure) : Lens L y (r.venue L) where
  base := Realization.Valid.base (e := r.toRealization)
  strong := r.strong
  preserves := r.preserves
  horizontal p :=
    r.stage_horiz (d.realization r) _ _ (T.mem_stages.mp p.property y)
  equivariant z _ p _ h := (congrArg r.cut h.symm).trans
    (r.stage_act (d.realization r) _ _ (T.mem_stages.mp p.property y) z)
  axis p _ h := (congrArg r.cut h.symm).trans (r.axis p)

end Active

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

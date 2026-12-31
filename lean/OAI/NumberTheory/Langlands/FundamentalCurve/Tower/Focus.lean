module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReadsAct
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Venue.Medium.PacketOptimizer
import OAI.Combinatorics.Langlands.AsymTest.Approx.AsymRange
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Reading through a lens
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

/-- A lens which realizes a marking. -/
structure Focus (A : Mark (L y)) (e : Venue (T.stages L).sys) : Prop extends Lens L y e where
  medium : e.Medium A.valid.tape ((L y).forward e.base e.m) A.label
  kernel {w : ℝ} (hw : 0 ≤ w) (f : Profile (L y).K) :
    ∃ q : (T.stages L).sys.pred (A.wire hw),
      T.enter y (A.label.kernel w f) = q.val ∧
      e.cut q = (e.lifted A.label).source.ker w f

omit [B.R.NeutralTensor] in
theorem Level.focus_projection_surj (M : T.Level) : Function.Surjective (TimeGroup.map M.proj) :=
  fun ⟨t,k⟩ => by obtain ⟨k,rfl⟩ := M.proj_surjective k; exact ⟨(t,k),rfl⟩

namespace Focus

variable {A : Mark (L y)} (h : Focus A e)
include h

theorem gap_test (hw : 0 ≤ w) (p : (T.stages L).sys.pred X)
    (r : (T.stages L).sys.pred (X ⊗ₒ A.wire hw)) (f) (z) :
    gap r.val (A.test y hw p.val f z) =
      gap (e.model.pair X (A.wire hw) r)
        ((e.lifted A.label).source.test ((L y).forward e.base e.m)
          w _ (e.cut p) f (TimeGroup.map (L y).proj z)) := by
  let p' := (stageAct L).act (T.here y z) p
  obtain ⟨q,hq,hq'⟩ := h.kernel hw (f.right (TimeGroup.map (L y).proj z))
  have ht := (e.model.pair_boxPlus p' q).trans
    (congrArg₂ Sb.boxPlus (h.equivariant z p p' rfl) hq')
  rw [KernelSource.test, ← ht, RankHom.gap_apply, ArithModel.pair_scale, one_mul,
    Mark.test, hq]
  rfl

variable [SecondCountableTopology T.K] [KernelAPI] [e.R.Ambient]
variable (hw : 0 ≤ w) (p : (T.stages L).sys.pred X)

theorem leak (r : (T.stages L).sys.pred (X ⊗ₒ A.wire hw)) :
    A.Leak y hw p.val r.val ↔ e.model.pair X (A.wire hw) r ≤
      (e.lifted A.label).source.sections ((L y).forward e.base e.m) w _ (e.cut p) := by
  rw [h.medium.good.sectionLaws.le_sections hw (h.horizontal p)]
  simp_rw [Mark.Leak, h.gap_test hw, KernelSource.IsSection,
    (L y).focus_projection_surj.forall]
  rfl

variable [(T.stages L).sys.Complete]

theorem realizes :
    ∃ q, A.Reads hw p q ∧ e.model.pair X (A.wire hw) q =
      (e.lifted A.label).source.sections ((L y).forward e.base e.m) w _ (e.cut p) := by
  obtain ⟨q,hq⟩ := (h.medium.good.sectionLaws.approx hw (h.horizontal p)).mem_range
    (e.model.pair X (A.wire hw)) (e.model.pair_scale ..) (h.medium.exists_test hw p)
  refine ⟨q,fun r => ?_,hq⟩
  rw [h.leak, ← hq]
  exact (RankHom.le_iff_le _ (by simp) _ _).symm


variable {hw} {p} {q : (T.stages L).sys.pred (X ⊗ₒ A.wire hw)}

theorem decode (hq : A.Reads hw p q) :
    e.model.pair X (A.wire hw) q =
      (e.lifted A.label).source.sections ((L y).forward e.base e.m) w _ (e.cut p) := by
  obtain ⟨r,hr,eq⟩ := h.realizes hw p
  exact hq.unique hr ▸ eq

theorem clear (hq : A.Reads hw p q) : e.model.d q = 0 := by
  rw [← e.model.d_pair, h.decode hq]
  exact h.medium.good.sectionLaws.clear_sections hw (h.horizontal p)

theorem capacity (hq : A.Reads hw p q) :
    (e.F.bundle X).degree.capacity (e.cut p) w = rk q / A.tape.mult := by
  have r := h.medium.good.sectionLaws.rk_sections hw (h.horizontal p)
  rw [← h.decode hq, RankHom.rk_apply, ArithModel.pair_scale, one_mul] at r
  rw [r]
  exact (mul_div_cancel_left₀ _ A.valid.tape.mult_pos.ne').symm

open Filter

theorem d_eq {e' : Venue (T.stages L).sys} [e'.R.Ambient] (h' : Focus A e')
    (p : (T.stages L).sys.pred X) :
    (e.F.bundle X).d (e.cut p) = (e'.F.bundle X).d (e'.cut p) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((e.F.bundle X).degree.tendsto_capacity_sub (e.cut p))
    ((e'.F.bundle X).degree.tendsto_capacity_sub (e'.cut p)) ?_
  filter_upwards [eventually_ge_atTop 0] with w hw
  obtain ⟨q,hq,-⟩ := h.realizes hw p
  rw [h.capacity hq, h'.capacity hq, show rk (e.cut p) = _ from e.emb.rk_app p,
    show rk (e'.cut p) = _ from e'.emb.rk_app p]

end Focus

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

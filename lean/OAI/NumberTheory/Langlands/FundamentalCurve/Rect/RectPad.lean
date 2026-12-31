module

import OAI.NumberTheory.Langlands.Profile.Tightening
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect.RectSecond
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.Profile.ShadowBasic

/-!
# First rectangle padding

Approximate the two profiles on the small side (`X` and `E`)
from within by tight ones; the resulting burden on the high side
is a compact roof under `A`. Cover that roof by regular profiles.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Rect

open ArithmeticIntersections Jet Profile TimeGroup Filter Set Topology

variable {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [T2Space G]
  {X A E : Profile G}

private def march (Y F : Profile G) := grow F.shadow Y.adjoint.shadow

private theorem marchRoof (Y F : Profile G) : IsRoof (march Y F) :=
  F.isRoof_shadow.grow Y.adjoint.isRoof_shadow

omit [T2Space G] in
private theorem memMarch (Y F : Profile G) (p) :
    p ∈ march Y F ↔
      ∃ q ∈ F.shadow, ∃ r ∈ Y.shadow,
        (q.1 * r.1⁻¹, q.2 + r.2 / scale (q.1 * r.1⁻¹)) = p := by
  have eq (q r : TimeGroup G × ℝ) : rise q (reflect r) =
      (q.1 * r.1⁻¹, q.2 + r.2 / scale (q.1 * r.1⁻¹)) := by
    unfold rise reflect
    dsimp only
    rw [scale_mul,scale_inv,div_mul_eq_div_div,div_inv_eq_mul,mul_comm (_ / _),mul_div_assoc]
  rw [march,shadow_adjoint]
  constructor
  · rintro ⟨q,hq,_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨_,hq,_,hr,(eq q r).symm⟩
  · rintro ⟨q,hq,r,hr,rfl⟩
    exact ⟨_,hq,_,⟨_,hr,rfl⟩,eq q r⟩

omit [T2Space G] in
private theorem march_le {Y F : Profile G} (hy : Y ≤ X) (hf : F ≤ E)
    (ty : Y.shadow = Y.subgraph) (tf : F.shadow = F.subgraph)
    (h : FirstRect X A E) :
    ∀ p ∈ march Y F, p.2 ≤ A p.1 := by
  intro p hp
  obtain ⟨q,hq,r,hr,rfl⟩ := (memMarch _ _ _).mp hp
  rw [tf] at hq
  rw [ty] at hr
  refine le_trans (add_le_add (hq.2.2.trans (hf _))
    (div_le_div_of_nonneg_right (hr.2.2.trans (hy _)) (scale_pos _).le)) ?_
  have k := h (q.1 * r.1⁻¹) r.1 (hr.1.trans_le (hy _))
  rw [inv_mul_cancel_right] at k
  exact k (hq.1.trans_le (hf _))

omit [T2Space G] in
private theorem march_use {Y F S : Profile G} (h : S.Covers (march Y F)) :
    FirstRect Y S F := by
  intro u x hx hu
  have p := h _ ((memMarch _ _ _).mpr ⟨_,F.shadow_mem hu,_,Y.shadow_mem hx,rfl⟩)
  simpa using p.le

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [T2Space G] in
private theorem tweak {S : Set (TimeGroup G × ℝ)} (hS : IsRoof S)
    {D : Profile G → Prop} (h : Pleat D) {A : Profile G}
    (ha : Continuous A) (hc : A.Covers S) :
    ∃ q, D q ∧ q ≤ A ∧ q.Covers S := by
  let f (p : TimeGroup G × ℝ) := A p.1 - p.2
  have hf : Continuous f := (ha.comp continuous_fst).sub continuous_snd
  obtain ⟨ε,hε,k⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε < f p := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨p,hp,m⟩ := hS.compact.exists_isMinOn h hf.continuousOn
    obtain ⟨ε,hε,le⟩ := exists_between (show 0 < f p from sub_pos.mpr (hc p hp))
    exact ⟨ε,hε, fun _ hq => le.trans_le (m hq)⟩
  obtain ⟨q,hq,le,ge⟩ := h.approx ha hε
  exact ⟨q,hq,le,fun p hp => (lt_sub_comm.mp (k p hp)).trans_le (ge _)⟩

open Arith
variable [CompactSpace G] [SecondCountableTopology G]
  {R : Arith} [Ambient R] {P : PrimePlaces R}
  {s : Sample P G} {M : ℝ} {b : Tape P M} {k : b.Label G}

private theorem fills (hk : Setup k s) : FillsRoofs k.Regular := by
  apply FillsRoofs.of_exists_cover
  intro S U rs hu sub
  obtain ⟨A,ha,hc,le⟩ := rs.exists_cover hu sub
  obtain ⟨q,⟨reg,lsc⟩,qa,cov⟩ := tweak rs (hk.separation.pleat hk.tape hk.label) ha hc
  exact ⟨q,lsc,reg,cov,(shadow_mono qa).trans le⟩

private theorem pad (hk : Setup k s) : HasPadding k := by
  intro X A E h
  obtain ⟨u,mon,hu,ul⟩ := exists_seq_strictMono_tendsto' (zero_lt_one (α := NNReal))
  obtain ⟨Y,t⟩ := X.exists_tightening' (kappa G) mon.monotone hu ul
  obtain ⟨F,v⟩ := E.exists_tightening' (kappa G) mon.monotone hu ul
  refine ⟨Y,F,t.tendsto,v.tendsto,fun i => ⟨t.le i,?_⟩⟩
  have r := marchRoof (Y i) (F i)
  have le := march_le (t.le i) (v.le i) (t.tight i).shadow_eq (v.tight i).shadow_eq h
  obtain ⟨S,c⟩ := fills hk r
  exact ⟨_,(r.profile_le A).mpr le,S,c.tendsto,fun j => ⟨march_use (c.covers j),c.good j⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Rect

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Rect

open ArithmeticIntersections Jet

theorem both [GenericAPI] [KernelAPI] : RectangleTheory where
  «first» hl hk _ _ _ _ _ _ _ hw hv h := first_padded hl hk hw hv (pad hk h)
  second hl hk _ _ _ _ _ _ _ hw hv h := second hl hk hw hv (pad hk) h

end OAI.NumberTheory.Langlands.FundamentalCurve.Rect

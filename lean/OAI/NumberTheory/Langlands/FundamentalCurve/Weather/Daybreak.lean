module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Stencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat.Blur
import OAI.NumberTheory.Langlands.FundamentalCurve.VatSupply
import OAI.NumberTheory.Langlands.FundamentalCurve.Wisps
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.Linarith

/-! # Glimmers from thin slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open WireClass

variable [IntervalAPI] [TotalKit R] [CampBudget]
  [T2Space G] [SecondCountableTopology G]

local notation "W" => (WireClass.all (R := R))

include h

set_option backward.isDefEq.respectTransparency.types false in
theorem glimmers (x : (W).space s.D.sub) (M) : ((W).quill s.D.sub).Glimmers x M := by
  intro c d ε he
  let k := h.here.lamp
  let y := (W).pageCut s.D.sub d
  obtain ⟨U,hu,m,hm,test⟩ := k.est.dist_jetCut k.slots (k.horizon.core y) he
  obtain ⟨V,hv,n,hn,j⟩ := h.band.thin M ε he
  have nr := (h.spin W).steady c ε he
  obtain ⟨b,bok,pos,reg,thin⟩ := h.band.small 0 _
    (inter_mem (inter_mem hu hv) nr) _ (lt_min hm hn)
  let w := b.mass + 1
  have bw : b.mass < w := lt_add_of_pos_right _ one_pos
  have ok := Lantern.broad (h.grade h.hasTape (h.band.zeroGrade bok))
  have ok' := ((W).deck s.D.sub).gok_ambient _ ok
  let v : Camp.Vat W s.D.sub l s w b := ⟨h.here,ok,bw⟩
  obtain ⟨p⟩ := v.supply x
  have mult := h.band.mult_pos
  have lenF (N) : len x.rep.D (v.drip x N) = t.mult * s.band l x 0 b N :=
    (x.len_rep _).trans (h.band.width ok' x N).symm
  refine ⟨⟨t.mult * b.mass,mul_pos mult pos,s.bandSet x 0 b,
    v.drip x,v.drip_rightExact x,v.blot x,rfl,t.mult,mult,p,?_,?_,?_,?_⟩⟩
  · intro Y r u
    rw [lenF,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ mult.le
    simpa using h.band.upper ok' x Y u
  · rw [lenF,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ mult.le
    have z := (abs_le.mp (j ok' 1 (by
      simpa using thin.mono (fun _ a => a.1.2) (min_le_right m n)) x)).1
    simp only [Profile.mass_zero,sub_zero,s.D.actPoint_one] at z
    linarith only [z]
  · rintro _ ⟨z,hz,rfl⟩
    dsimp only
    erw [(h.spin W).actPoint]
    exact (reg (a := z) (by simpa using hz)).2 x
  · refine (v.error x d).trans ?_
    have sk : Jet.Skein (b-0) U m {1} := by
      simpa using Jet.skein_singleton (thin.mono (fun _ a => a.1.1) (min_le_left m n))
    have yy := (h.spin W).has y
    simpa only [Profile.mass_zero,sub_zero] using test ok v.ready bw y rfl
      (Set.finite_singleton _) (fun z hz =>
        ((h.turns 1).2 z hz _ _ yy).trans (s.D.eval_one yy)) sk

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather

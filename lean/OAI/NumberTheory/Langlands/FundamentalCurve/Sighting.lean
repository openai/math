module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lantern
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Skein
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Wisps
import OAI.NumberTheory.Langlands.Gauge
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.GapOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.IsReading.GapChange

/-!
# Controlling a band in one sighting

Encode one or several centers giving exactly the same translate.
The estimate uniform in centers uses thinness across this whole region.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
variable [Ambient R] {W : WireClass R} {S : HStage R W}

open Jet Filter Topology

def Sighting (s : Sample P G) (x y : Point S.H) (Z : Set (TimeGroup G)) : Prop :=
  Z.Finite ∧ ∃ f : BasedTMap S.F S.F, ∃ r : f.Ranked, y = r.spec x ∧
    ∀ z ∈ Z, ∀ (X) (p : (S.F.bundle X).Cut),
      s.act _ z (S.realize.cut p) = S.realize.cut (f.cut p)

namespace Lantern
variable (h : Lantern l s S)

private theorem gap_jet {w : ℝ} {a b : Profile G}
    (j : S.HasJet S l s w a b) (x : Point S.H)
    {X} {p q} (hp : (S.F.bundle X).Rational p) (hq : (S.F.bundle X).Rational q) :
    readGap (fun Y => x ((S.jet S l s w a b).c Y)) ((S.F.bundle X).sat p) ((S.F.bundle X).sat q)
      = x.spGap _ (S.jetCut S l s w a b p) (S.jetCut S l s w a b q) := by
  obtain ⟨u,v,e⟩ := x.read.gap_change _ _ _ (j.baseIso X) hp hq rfl rfl
  exact e.trans (x.spGap_eq u v).symm

include h

theorem thin [IntervalAPI] (Y) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ k : ℝ, 0 < k ∧
      ∀ {x y : Point S.H} {Z}, Sighting s x y Z →
      ∀ {w a b}, (S.slots l).GOK w a b → Skein (b - a) U k Z →
        |S.through S l s x a b Y - (b.mass - a.mass) * y Y| ≤ (b.mass - a.mass) * ε := by
  obtain ⟨X,⟨g⟩⟩ := h.horizon.generates.gauge Y
  obtain ⟨U,hu,c,hc,E⟩ := h.est.dist_jetCut h.slots (h.horizon.core g.u) (half_pos he)
  obtain ⟨V,hv,d,hd,E'⟩ := h.est.dist_jetCut h.slots (h.horizon.core g.v) (half_pos he)
  refine ⟨_,inter_mem hu hv,_,lt_min hc hd,?_⟩
  rintro x _ Z ⟨fin,f,r,rfl,hf⟩ w a b ok sk
  have rank (p : (S.F.bundle X).Cut) :
      rk (S.realize.cut (f.cut p)) = rk (S.realize.cut p) :=
    ((S.realize.frame X).rank S.realize.rank_eq (f.cut p)).trans (((f.frame X).rank r p).trans
      ((S.realize.frame X).rank S.realize.rank_eq p).symm)
  have o := broad ok
  have j := h.hasJet o
  have eu := E o j (by simp) _ (rank _) fin (fun z hz => hf z hz X g.u)
    (sk.mono Set.inter_subset_left (min_le_left ..))
  have ev := E' o j (by simp) _ (rank _) fin (fun z hz => hf z hz X g.v)
    (sk.mono Set.inter_subset_right (min_le_right ..))
  have lip := (x.spGap_lipschitz _ _ _ _ _).trans (add_le_add eu ev)
  rw [Real.dist_eq, x.spGap_right _ (f.visible_cut r g.ru.visible) (f.visible_cut r g.rv.visible),
    ← f.spGap_cut r x g.ru.visible g.rv.visible, h.valid.rank_grade o, S.slots_mult] at lip
  have read := g.read (j.probe x.probe)
  rw [one_mul, gap_jet j x g.ru g.rv] at read
  apply le_of_mul_le_mul_left _ h.mult_pos
  rw [← abs_of_pos h.mult_pos, ← abs_mul]
  nth_rw 1 [abs_of_pos h.mult_pos]
  rw [mul_sub,HStage.through,mul_div_cancel₀ _ h.mult_pos.ne', read, g.point]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp lip).2], by linarith only [(abs_le.mp lip).1]⟩

end Lantern
end OAI.NumberTheory.Langlands.FundamentalCurve

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.WatchDiag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchGamma
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GammaReal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Envelope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Patching through a common envelope

An upper bound for rank modulo a Γ-cut, from two vanishing rectangles
via the observation estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {i y : J} {X : B.R.N} {e : T.Active y}
    (d : e.Diagonal) (hi : i ≠ y)

/-- The integral envelope of the cut `p` at depth `b`. -/
def hood (p : (T.prod J).pred X) (b : Profile T.K) :=
  (e.F.bundle X).sat (e.cut p) ⊔ (e.F.bundle X).dark (d.negative i hi b)

def Spout (q p : (T.prod J).pred X) (b : Profile T.K) : Prop :=
  (e.F.bundle X).sat (e.cut q) ≤ d.hood hi p b

variable {q p n : (T.prod J).pred X} {a b u : Profile T.K}

variable {d hi} in
theorem Spout.eclipse (h : d.Spout hi q p b) (hu : u ≤ a + b) :
    (d.negative i hi a).eclipse ((e.F.bundle X).sat (e.cut q)) ≤ d.hood hi p u := by
  let L := d.lines i hi
  refine le_trans ((d.negative i hi a).eclipse_monotone h) ?_
  unfold hood
  rw [Form.eclipse_sup, (e.F.bundle X).eclipse_dark (L.negative_le _) (L.negative_le _),
    ← L.negative_add]
  exact sup_le_sup (Form.eclipse_le ..) ((e.F.bundle X).dark_mono
    (L.negative_anti hu) (L.negative_le _))

variable [ActiveTapeAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [e.Valid] [d.Good]
    (A : T.Atlas) [A.Valid] {w : ℝ}
    [PenaltyAPI] [e.R.Ambient]

variable {d hi} in
theorem Spout.rect (h : d.Spout hi q p b) (hq : (T.const y).mem q)
    (hu : u ≤ a + b) (hw : 0 < w) :
    e.Watches A (A.label.source.focusing w 1) hw.le (d.hood hi p u)
      ((T.prod J).ten.rect (A.kernel i hw.le a) q) := by
  apply ((d.watches_kernel A hi hw le_rfl a X).inf
    (Watches.of_const e A _ hw.le hq)).mono
  rw [← (e.F.bundle X).eclipse_sat ((d.lines i hi).negative_le _) _
    (((e.clear_iff _).mpr hq).asRat.isSat.2)]
  exact h.eclipse hu

omit [PenaltyAPI] [SecondCountableTopology T.K] [d.Good] in
private theorem hood_bound
    (hp : (e.F.bundle X).Rational (e.cut p)) (hn : (T.const y).mem n)
    (hpn : p ⊓ n = ⊥) (h : d.Spout hi n p b) (ha : a.mass ≤ w) (hu : u ≤ a + b) :
    e.R.capacity w (d.hood hi p u).obj -
      e.R.capacity w ((e.F.bundle X).sat (e.cut p)).obj ≤
      -(T.d y p).toReal + w * (rk (⊤ : (T.prod J).pred X) - rk p) - u.mass * rk n := by
  let L := d.lines i hi
  have hc := (e.clear_iff _).mpr hn
  rw [← e.d_cut, hp.d_eq, EReal.toReal_coe]
  have hr {p : (T.prod J).pred X} (hp : (e.F.bundle X).Rational (e.cut p)) :
      e.R.rk ((e.F.bundle X).sat (e.cut p)).obj = rk p :=
    hp.rk_at_sat.trans (e.rk_cut _)
  have ht : e.R.rk (e.F.bundle X).obj = rk (⊤ : (T.prod J).pred X) := by
    rw [← (e.F.bundle X).rank_eq_rk, ← e.rk_cut, e.cut_top, Sb.rk_top]; rfl
  rw [← ht, ← hr hp, ← hr hc.asRat, sub_eq_add_neg (b := u.mass * _),
    ← neg_mul, ← L.deg_negative]
  apply (e.F.bundle X).capacity_envelope (e.neutral_bundle X).obj hp.isSat.2
    (hc.sat_neutral (e.neutral_bundle X)) ?_ (L.negative_le _) (L.negative_le _) ?_
    (h.eclipse hu)
  · rw [← hp.sat_inf hc.asRat, ← e.cut_inf, hpn, e.cut_bot, Bundle.sat_bot]
  · rwa [L.deg_negative, ← sub_eq_add_neg, sub_nonneg]

theorem patch [KernelAPI] [A.Unit]
    {a' b' : Profile T.K} (hw : 0 < w)
    (hp : (e.F.bundle X).Rational (e.cut p)) (hn : (T.const y).mem n)
    (hq : (T.const y).mem q) (hpn : p ⊓ n = ⊥)
    (h : d.Spout hi n p b) (h' : d.Spout hi q p b')
    (ha : a.mass ≤ w) (hu : u ≤ a + b) (hu' : u ≤ a' + b') :
    rk (A.Γ y hw.le p ⊔ (T.prod J).ten.rect (A.kernel i hw.le a) n ⊔
      (T.prod J).ten.rect (A.kernel i hw.le a') q) - rk (A.Γ y hw.le p) ≤
      -(T.d y p).toReal + w * (rk (⊤ : (T.prod J).pred X) - rk p) - u.mass * rk n := by
  apply le_trans _ (d.hood_bound hi hp hn hpn h ha hu)
  apply sub_le_sub
  · have hout := (((e.watches_Γ A hw le_rfl p hp).sup (h.rect A hn hu hw)).sup
      (h'.rect A hq hu' hw)).mono (show _ ≤ d.hood hi p u from sup_le
        (sup_le le_sup_left le_rfl) le_rfl)
    have : (A.label.source.focusing w 1).NeBot := by
      rw [← e.focusing_atlas]
      exact KernelSource.CanFocus.neBot (e.source_good A).canFocus hw 1
    simpa only [A.mult, one_mul] using hout.bound hw le_rfl

  · have hr : rk (A.Γ y hw.le p) = A.tape.mult *
        e.R.capacity w ((e.F.bundle X).sat (e.cut p)).obj := by
      rw [hp.capacity_sat, Atlas.Γ, RankPP.rk_map_hom, ← e.rk_cut₂, e.cut₂_sections]
      exact (e.source_good A).sectionLaws.rk_sections hw.le (e.core p)
    rw [hr, A.mult, one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal

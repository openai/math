module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.March
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Ascent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Shift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Climbing via kernel floors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open LieTheory.Langlands

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

open Diffusion
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
variable {f a b : Profile G} {E : Profile G → ℝ≥0∞} {F : Diffusion.Frame G}

variable {l : t.Label G} {i : Box L} {u v : ℝ}

structure East (l : t.Label G) (i : Box L) (f : Profile G)
    (E : Profile G → ℝ≥0∞) (m : Sample P G) : Prop extends Radiant l i f where
  one : t.mult = 1
  setup : Setup l m
  interp : l.Interpolates
  reg {a : Profile G} : Smooth a → l.Regular a
  affine {a : Profile G} {v : ℝ} : a.mass < v →
    (jetSource l).height v a = ENNReal.ofReal ((v-a.mass)*a.moment) + E a

namespace East

variable {m : Sample P G} (r : East l i f E m)
include r

variable [Ambient R]
local notation:max "K" => l.kernel u
local notation:max "T" => t.T u


private theorem base [KernelAPI] (ha : Smooth a) (lt : a.mass < u) (fin : E a ≠ ∞) :
    (T).Rational (K a) ∧ LowStrike T ⊥ (K a) (-a.moment) (E a).toReal := by
  have pos := a.mass_nonneg.trans lt.le
  have g := r.setup.good
  have k : rk (K a) = u-a.mass :=
    (g.toRankLaws.rk_ker_of_le lt.le).trans (by change t.mult * _ = _; rw [r.one,one_mul])
  have d : (T).d (K a) = ((-(a.moment * rk (K a) + (E a).toReal) : ℝ) : EReal) :=
    (g.toRankLaws.d_ker pos a).trans (by
      rw [r.affine lt]
      change -((t.mult : EReal) * _) = _
      rw [r.one, EReal.coe_one, one_mul, k, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg (sub_nonneg.mpr lt.le) a.moment_nonneg),
        EReal.coe_neg, EReal.coe_add, EReal.coe_ennreal_toReal fin, mul_comm a.moment])
  refine ⟨Bundle.d_ne_bot.mp (d ▸ EReal.coe_ne_bot _), ?_⟩
  intro V _ le rv
  have c : (T).degree.capacity (K a) a.moment = 0 :=
    g.regular.slope ha.continuous.lowerSemicontinuous pos
  have b : (T).d V + ((a.moment * rk V : ℝ) : EReal) ≤ (0:ℝ) :=
    c ▸ (T).degree.reward_le_capacity a.moment le
  rw [← rv.coe_rd, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  rw [Bundle.rd, d, EReal.toReal_coe]
  linarith only [b]


theorem ascent [KernelAPI] (s : Stairs F E f) (w : ℝ) :
    ∃ k, Ascent l i f w k := by
  let v₀ := s.C + 1
  obtain ⟨k,shift⟩ := r.shift v₀ w (-s.C)
  refine ⟨k, ?_⟩
  intro v q h hw step
  have ok {a : Profile G} (ha : Smooth a) (v) : l.SlotOK v (f ⊓ a) :=
    r.inf (r.fits v) r.box (r.reg ha)
  apply march s (D := Steps l f) (fun _ ha => ⟨(ok ha 0).regular, inf_le_left⟩) hw
  intro z hz
  filter_upwards [shift v z hz, step z hz]
  rintro _ move go a b rfl ha hb ab n bn
  have p : Tile l i f (f ⊓ a) (f ⊓ b) :=
    ⟨r.toDesk, fun w => ⟨ok ha w, ok hb w, inf_le_inf_left _ ab⟩, inf_le_left⟩
  have small : (a ⊔ (f ⊓ b)).mass < v₀ :=
    (Profile.mass_le_mass ((sup_le ab inf_le_right).trans bn)).trans_lt
      ((s.mass n).trans_lt (lt_add_one _))
  obtain ⟨rat,low⟩ := r.base ha ((Profile.mass_le_mass le_sup_left).trans_lt small) (s.wave.smooth ha)

  have bound := (Profile.moment_le_moment (ab.trans bn)).trans (s.moment n)
  have eq : a ⊓ (f ⊓ b) = f ⊓ a := by rw [inf_left_comm, inf_eq_left.mpr ab]
  exact go _ (p.low (move p _ (p.of_kernel r.interp a eq small rat
    (low.weaken (neg_le_neg bound)))))

end East

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Approximating by thick profiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

variable {p q : Port L} {w u : ℝ} {f : Profile G}

theorem WideEnough.double (h : WideEnough l) (le : p ≤ q)
    (hp : p.Fits w f) (hq : q.Fits u f) (hm : 0 < f.mass) :
    ∃ g : ℕ → Profile G, Tendsto g atTop (𝓝 f) ∧
      ∀ n, (g n).mass < f.mass ∧ p.Thick l w (g n) ∧ q.Thick l u (g n) := by
  have fit : p.Fits f.mass f := by cases p; exact le_rfl; exact hp
  obtain ⟨g,hg,H⟩ := h.dense hm le_rfl fit
  refine ⟨g,hg,fun n => ?_⟩
  obtain ⟨lt,t⟩ := H n
  refine ⟨lt, ⟨t.toFirm, ?_, t.lsc⟩, ⟨t.toFirm, ?_, t.lsc⟩⟩
  · cases p with
    | tape => exact lt.trans_le hp
    | slot => exact t.broad
  · cases q with
    | tape => exact lt.trans_le hq
    | slot B =>
      cases p with
      | tape => exact False.elim le
      | slot => exact le_trans t.broad (Box.profile_mono le)

theorem PacketLaws.top (h : PacketLaws l) (hp : p.Fits w f) (hm : f.mass ≤ 0) :
    p.F l w f = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [Sb.rk_top, h.rank hp, hm.antisymm f.mass_nonneg, mul_zero, sub_zero]
  exact le_rfl

theorem PacketLaws.continuous (h : PacketLaws l) (hp : p.Valid w) :
    Continuous (p.F l w) := by
  apply LipschitzWith.continuous (K := t.mult.toNNReal)
  exact LipschitzWith.of_dist_le_mul fun f g => (h.dist_le hp f g).trans
    (mul_le_mul_of_nonneg_right (le_max_left t.mult 0) dist_nonneg)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.OnSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Releasing a degree pre-test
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

namespace PreTest

variable {C : R.Bundle} {Y : TimeGroup G → C.Cut} {J : Tests t C}
variable (h : PreTest l C Y J) (B : Box L) (w : ℝ)
include h

local notation "S" => t.S B w
local notation "T" => C.tensor (t.S B w)
local notation "F" => l.slotK B w
local notation "D" z:arg => AF.sub (tLeft C.gen) (l.slotK B w z)
local notation "f" => B.profile (G := G)

theorem rat : (T).Rational (J B w) :=
  Bundle.d_ne_bot.mp (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h.degree B w))

variable [Ambient R] (ht : t.Valid) (hl : l.Valid) (hs : l.Separation)
include ht hl hs

theorem screen :
    Screen C (S) F (J B w) (fun a => l.Regular a ∧ a ≤ f) t.mult (rk (Y 1)) (C.rd (Y 1)) where
  splits := (hs.splits ht hl).restrict _ (fun _ _ _ _ s _ => s.trans)
  nonneg := (hl.slot_laws ht B w).nonneg
  anti := (hl.slot_laws ht B w).anti
  rat ha := ha.1 B w
  rank ha := by
    rw [← (hl.slot_laws ht B w).rank_fit ha.2,
      show rk (⊤ : (S).Cut) = (S).rank from Sb.rk_top _, sub_sub_cancel]
  ratX := h.rat B w
  thin z := by
    refine ⟨_, h.rational z, h.rank z, h.scale_d z, fun ε hε => ?_⟩
    obtain ⟨_,hu,_,hc,k⟩ := h.thin ε hε
    filter_upwards [Profile.edge_valid _ z, Profile.edge_thin _ z hu hc] with i hi e
    exact k hi.2.2 hi.2.1.2 e

variable [TiltAPI]

theorem sat {a} (ha : a ≤ f) (ra : l.Regular a) :
    (T).sat (J B w) ⊔ (T).sat (D a) = (T).sat (J B w ⊔ D a) := by
  have q := h.degree B w
  rw [← (h.rat B w).coe_rd, EReal.coe_le_coe_iff] at q
  have k := hl.slot_laws ht B w
  have g (z) : grCut (D z) (D 0) (J B w) = J B w ⊔ D z := by
    rw [k.zero, AF.sub_top, grCut_hi_top]
  have gf : grCut (D f) (D 0) (J B w) = J B w := by
    rw [g,k.profile,AF.sub_bot,sup_bot_eq]
  have e : Screen.slack C (S) F (J B w) t.mult (rk (Y 1)) (C.rd (Y 1)) 0 f ≤ 0 := by
    rw [Screen.slack, gf, k.zero,k.profile,AF.sub_bot,Bundle.rd_top,Bundle.rd_bot,Bundle.rd_bot,
      sub_zero,sub_zero,tsub_zero, Box.moment_profile]
    exact sub_nonpos.mpr q
  have a' := ((h.screen B w ht hl hs).tight ⟨hl.regular_zero ht,bot_le⟩ ⟨ra,ha⟩
    ⟨hl.regular_profile ht B,le_rfl⟩ bot_le ha e).2.2
  rwa [gf,g] at a'

variable [T2Space G] [SecondCountableTopology G]

theorem onSup {a} (ha : a ≤ f) {v : R.Place} (s : Specialization v) [s.Good] {x y} :
    OnSup s x y (T) (J B w) (D a) :=
  OnSup.dense (port := Port.slot B) ht hl hs (hl.slot_laws ht B w).continuous
    tendsto_const_nhds (fun _ => hl.regular_profile ht B) tendsto_const_nhds
    (fun _ _ le r =>
      OnSup.sat (h.rat B w) ((r B w).left_cyl C) (h.sat B w ht hl hs le r)) ha

theorem release : TestLaws l C Y J where
  toTestWeak := h.toTestWeak
  grade {B} w {_ _} le hb p hp _ _ :=
    letI := ht.places.spec hp
    (h.onSup B w ht hl hs hb (P.spec p)).grade (h.onSup B w ht hl hs (le.trans hb) _)
      ((tLeft C.gen).sub_mono ((hl.slot_laws ht B w).anti le))

end PreTest

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet

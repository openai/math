module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.Mor.QuotIsoRank
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.Rect.RectLattice
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PacketDensity
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Jet rectangles
-/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands

/-!
## First rectangle, regular coefficient cut

Use the two-factor masked inequality on sections after a prior.
Their images on the jet grade satisfy the rectangle inequality.
The rank spanned there is measured by the section capacity increment; it
approaches the full jet rank when we widen, if our cut is rational.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Rect
open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} [Ambient R] {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {P : PrimePlaces R} {s : Sample P G}
  {L M : ℝ} {a : Tape P L} {b : Tape P M} {l : a.Label G} {k : b.Label G}
  {p : Port L} {w v : ℝ} {H X A E : Profile G}
variable [KernelAPI] [GenericAPI]

omit [GenericAPI] in
theorem core (hk : Setup k s) (hv : 0 ≤ v) (F : Profile G) :
    s.Core (b.T v) (k.kernel v F) := hk.good.sectionLaws.core_ker hv F

omit [KernelAPI] in
theorem anti (hk : Setup k s) (hv : 0 ≤ v) :
    Antitone (k.kernel v) := hk.genericLaws.packet.anti (P₀ := .tape) hv

def defect (l : a.Label G) (k : b.Label G) (s : Sample P G) (p : Port L) (w v : ℝ)
    (H X A E : Profile G) :=
  gap (layer l s p w H (H + X) (b.T v) (k.kernel v A))
    ((k.kernel v E).boxPlus (p.F l w (H + X)))
private theorem widen (hl : Setup l s) (hk : Setup k s)
    (hw : p.Fits w (H+X)) (hv : 0 ≤ v)
    {w' : ℝ} (hww' : w ≤ w') (h' : (H+X).mass ≤ w') :
    defect l k s p w v H X A E = defect l k s .tape w' v H X A E := by
  have le : H ≤ H + X := le_self_add
  have hwl := hw.mono le
  have hwr := hw.up hww'
  have hwt : (Port.tape (L := L)).Fits w' (H+X) := h'
  have hc := core hk hv A
  have hd := (hl.genericLaws.layers le hwr).den_le hc
  have hb : p.D l w' (H+X) (b.T v) ≤ (k.kernel v E).boxPlus (p.F l w' (H+X)) :=
    le_sup_right
  have hh := hl.genericLaws.packet
  obtain ⟨q,hq⟩ := hl.tape.uses_nonempty
  trans defect l k s p w' v H X A E
  · rw [defect, defect,
      ← (hh.radD hw hq hww' _).gap_pull (Mor.gap_gc _) hd hb, Sb.boxPlus_pullR,
      (hh.rad hw hq hww').pull, layer, layer, Mor.pull_inf,
      (hh.radD hwl hq hww' _).pull, (hl.genericLaws.lift hw).rad hc hq hww']
  · have ho := p.le_tape
    rw [defect, defect, ← (hh.resD hwt ho hwr _).gap_pull (Mor.gap_gc _) hd hb,
      Sb.boxPlus_pullR, (hh.res hwt ho hwr).pull, layer, layer, Mor.pull_inf,
      (hh.resD (hwt.mono le) ho (hwr.mono le) _).pull,
      (hl.genericLaws.lift hwt).res hc ho hwr]
omit [KernelAPI] [GenericAPI] in
private theorem gap_bound {α : Type*} [Lattice α] [Ranked α]
    (y z d a b : α) (dle : d ≤ y ⊓ z) (ale : a ≤ y ⊓ z) (he : a ⊓ d = b) :
    gap y z ≤ (rk y - rk d) - (rk a - rk b) := by
  have hm := rk_mono (sup_le ale dle)
  have e := rk_sup_add_rk_inf a d
  rw [he] at e
  rw [gap]
  linarith only [e, hm]

local notation "tape" => Port.tape (L := L)
local notation "C" => b.T v
local notation "KA" => k.kernel v A
local notation "cap" => Degree.capacity (Bundle.degree C) KA
local notation "prior" => KernelSource.prior (jetSource l) s w (b.T v) KA

private theorem masked (hl : Setup l s) (hk : Setup k s)
    (hw : (H+X).mass ≤ w) (hv : 0 ≤ v) (h : FirstRect X A E) :
    defect l k s tape w v H X A E ≤
      a.mult * X.mass * rk KA -
        (a.mult * cap (w-H.mass) - a.mult * cap (w-(H+X).mass)) := by
  have pos : 0 ≤ w := (H+X).mass_nonneg.trans hw
  have fit : (tape).Fits w (H+X) := hw
  have hc := core hk hv A
  have le : H ≤ H + X := le_self_add
  have hp (M : Profile G) : a.mult * cap (w-M.mass) = rk (prior M) :=
    (hl.good.sectionLaws.rk_prior pos hc M).symm
  have e : X.mass = (H + X - H).mass := by rw [add_tsub_cancel_left]
  rw [hp H, hp (H+X), e, eq_sub_iff_add_eq'.mpr
    ((hl.genericLaws.layers le fit).rank hc).symm]
  apply gap_bound
  · exact le_inf ((hl.genericLaws.layers le fit).den_le hc) le_sup_right
  · apply le_inf
    · refine le_inf ?_ inf_le_right
      refine le_trans ?_ ((hl.genericLaws.lift fit).image_le hc pos)
      rw [baseImage, Port.evG_tape, tMap_aid, Mor.aid_push]
      exact inf_le_left.trans le_sup_left
    · have hr : A.Rect E X := by
        intro x y hx hy
        have := h (x * y⁻¹) y hy
        rw [inv_mul_cancel_right] at this
        exact this hx
      have hz : (jetSource k).ker v 0 = ⊤ :=
        hk.genericLaws.packet.zero (P₀ := .tape) hv
      have hh := (hk.good.pair hl.good).masked hv pos hr 0 H
      rw [hz, Sb.top_tensor, zero_add] at hh
      exact hh
  · have he : (jetSource l).ker w (H+X) ≤ (jetSource l).ker w H :=
      anti hl pos le
    rw [KernelSource.prior, KernelSource.prior, inf_assoc]
    exact congrArg (_ ⊓ ·) (inf_eq_right.mpr ((tLeft (C).gen).sub_mono he))

open Set

omit [KernelAPI] [GenericAPI] in
private theorem decrement {x d : ℝ} (hx : 0 ≤ x) (y : ℝ) (f : ℝ → ℝ)
    (hb : ∃ z, ∀ t, z ≤ f t) (hd : ∀ t ≥ y, d ≤ f t - f (t+x)) :
    d ≤ 0 := by
  obtain ⟨z,hz⟩ := hb
  have hbb : BddBelow (f '' Ici y) := ⟨z, by rintro _ ⟨t,_,rfl⟩; exact hz t⟩
  set s := f '' Ici y
  have h : d + sInf s ≤ sInf s := by
    refine le_csInf (nonempty_Ici.image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    have he : f (t+x) ∈ s :=
      ⟨_, le_trans ht (le_add_of_nonneg_right hx), rfl⟩
    linarith only [hd t ht, csInf_le hbb he]
  exact add_le_iff_nonpos_left.mp h
theorem first_regular (hl : Setup l s) (hk : Setup k s)
    (hw : p.Fits w (H+X)) (hv : 0 ≤ v) (h : FirstRect X A E) (reg : k.Regular A) :
    layer l s p w H (H+X) C KA ≤ (k.kernel v E).boxPlus (p.F l w (H+X)) := by
  apply gap_nonpos.mp
  change defect l k s p w v H X A E ≤ 0
  refine decrement X.mass_nonneg (max w 0)
    (fun t => a.mult * (cap t - t * rk KA)) ?_ ?_
  · have rr : (C).Rational KA :=
      hk.genericLaws.packet.rational (P₀ := .tape) hv reg
    refine ⟨a.mult * R.deg ((C).sat KA).obj, fun t =>
      mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_) hl.tape.mult_pos.le⟩
    exact (C).degree.le_capacity t le_rfl rr.d_eq.ge
  intro t ht
  have hb : w ≤ (H+X).mass + t := (le_max_left ..).trans
    (ht.trans (le_add_of_nonneg_left (H+X).mass_nonneg))
  have hr : (H+X).mass ≤ (H+X).mass + t := le_add_of_nonneg_right
    ((le_max_right ..).trans ht)
  rw [widen hl hk hw hv hb hr]
  refine (masked hl hk hr hv h).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, Profile.mass_add, add_assoc, add_sub_cancel_left,
    add_comm X.mass t]
  ring
open Filter Topology

def Padded (D : Profile G → Prop) (X A E : Profile G) : Prop :=
  ∃ Y F : ℕ → Profile G, Tendsto Y atTop (𝓝 X) ∧ Tendsto F atTop (𝓝 E) ∧
    ∀ n, Y n ≤ X ∧ ∃ Q ≤ A, ∃ S : ℕ → Profile G,
      Tendsto S atTop (𝓝 Q) ∧ ∀ m, FirstRect (Y n) (S m) (F n) ∧ D (S m)
omit [Ambient R] [GenericAPI] [KernelAPI] in
private theorem cc {f : AF R.G R.G} {Z : R.G} {r : ℝ}
    (h : f.Scales r) (hr : 0 ≤ r) :
    Continuous (f.sub (X := Z)) := by
  refine LipschitzWith.continuous (K := ⟨r, hr⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Sb.dist_eq, Sb.dist_eq, h.sbDist_mul]
  exact le_rfl

attribute [local instance] RankMetric.topologicalLattice RankMetric.orderClosedTopology

theorem first_padded (hl : Setup l s) (hk : Setup k s)
    (hw : p.Fits w (H+X)) (hv : 0 ≤ v) (h : Padded k.Regular X A E) :
    layer l s p w H (H+X) C KA ≤ (k.kernel v E).boxPlus (p.F l w (H+X)) := by
  obtain ⟨Y,F,ty,tf,r⟩ := h
  have ck : Continuous (k.kernel v) :=
    hk.genericLaws.packet.continuous (p := .tape) hv
  have t : Tendsto (fun n => (k.kernel v (F n)).boxPlus (p.F l w (H+Y n)))
      atTop (𝓝 ((k.kernel v E).boxPlus (p.F l w (H+X)))) := by
    apply Tendsto.sup_nhds
    · exact ((cc (tRight_scales _) ((len _).nonneg _)).tendsto _).comp
        ((ck.tendsto _).comp tf)
    · exact ((cc (tLeft_scales _) ((len _).nonneg _)).tendsto _).comp
        (((hl.genericLaws.packet.continuous hw.valid).tendsto _).comp
          (tendsto_const_nhds.add ty))
  refine ge_of_tendsto t (Eventually.of_forall fun n => ?_)
  obtain ⟨yle,Q,qle,S,ts,hS⟩ := r n
  have le := add_le_add_right yle H
  have sub : layer l s p w H (H+X) C KA ≤ layer l s p w H (H+Y n) C (k.kernel v Q) := by
    refine inf_le_inf ?_ le_rfl
    rw [← (hl.genericLaws.lift hw).restrict (core hk hv Q) le]
    exact le_sup_of_le_left (hl.genericLaws.mono hw (core hk hv A) (core hk hv Q)
      (anti hk hv qle))
  have t' := hl.genericLaws.tendsto_cut (hw.mono le) (core hk hv Q)
    (Eventually.of_forall fun m => core hk hv (S m)) ((ck.tendsto _).comp ts)
  refine sub.trans (le_of_tendsto (t'.inf_nhds tendsto_const_nhds) ?_)
  exact Eventually.of_forall fun m =>
    first_regular hl hk (hw.mono le) hv (hS m).1 (hS m).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Rect

/-!
## Second rectangle via refinement

Applying the shorter argument of `RectLattice` to jet grades.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Rect
open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} [Ambient R] {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {P : PrimePlaces R} {s : Sample P G}
  {L M : ℝ} {a : Tape P L} {b : Tape P M} {l : a.Label G} {k : b.Label G}
  {p : Port L} {w v : ℝ} {H X A E : Profile G}
def HasPadding (k : b.Label G) : Prop :=
  ∀ {X A E}, FirstRect X A E → Padded k.Regular X A E

variable [GenericAPI] [KernelAPI]

local notation "C" => b.T v
local notation "S" => p.S a w
local notation "D" => p.D l w
local notation "K" => k.kernel v
local notation "J" => layer l s p w H
local notation "column" => AF.sub (tRight (Bundle.gen S))

omit [KernelAPI] in
private theorem cyl_gap (hl : Setup l s) (hw : p.Fits w (H+X)) (U : (C).Cut) :
    gap (column U ⊓ D H C) (D (H+X) C) = a.mult * X.mass * rk U := by
  have le : H ≤ H + X := le_self_add
  have hb := hl.genericLaws.packet
  rw [gap_eq]
  change rk (U.grCol (p.F l w (H+X)) (p.F l w H)) - _ = _
  rw [Sb.rk_grCol U (hb.anti hw.valid le),
    hb.rank hw, hb.rank (hw.mono le), Profile.mass_add]
  unfold Port.D
  ring
omit [KernelAPI] in
private theorem jet_gap (hl : Setup l s) (hw : p.Fits w (H+X)) {U : (C).Cut} (hu : s.Core C U)
    {Y} (hy : Y ≤ X) :
    gap (J (H+X) C U) (D (H+Y) C) = a.mult * Y.mass * rk U := by
  have le := add_le_add_right hy H
  have h := hl.genericLaws.layers (show H ≤ H+Y from le_self_add) (hw.mono le)
  rw [gap_eq]
  change rk (grCut (D (H+Y) C) (D H C) (jet l s p w (H+X) C U)) - _ = _
  rw [h.grade hu le hw, h.rank hu, add_sub_cancel_left, add_tsub_cancel_left]

omit [KernelAPI] [GenericAPI] [T2Space G] [SecondCountableTopology G] in
private theorem F_sup (hl : Setup l s) (hw : p.Valid w) (R₁ R₂ : Profile G) :
    p.F l w (R₁ ⊔ R₂) = p.F l w R₁ ⊓ p.F l w R₂ := by
  cases p with
  | tape => exact hl.good.ker_sup hw _ _
  | slot i => exact (hl.label.slot_laws hl.tape i w).sup _ _
private theorem laws (hl : Setup l s) (hk : Setup k s)
    (hw : p.Fits w (H+X)) (hv : 0 ≤ v) (pad : HasPadding k) :
    Laws (fun Y => D (H+Y) C)
      (fun B => J (H+X) C (K B)) (fun B => column (K B) ⊓ D H C)
      X v (a.mult * b.mult) := by
  have g := hl.genericLaws
  have danti : Antitone (fun F => D F C) := fun _ _ h =>
    (tLeft _).sub_mono (g.packet.anti hw.valid h)
  have rkK (B) : rk (K B) = b.mult * max (v - B.mass) 0 := hk.good.rk_ker hv B
  constructor
  · exact mul_nonneg hl.tape.mult_pos.le hk.tape.mult_pos.le
  · exact fun le _ => danti (add_le_add_right le _)
  · intro Y Z _
    have e : H + (Y ⊔ Z) = (H+Y) ⊔ (H+Z) := Profile.ext fun t => add_sup _ _ _
    unfold Port.D
    rw [e, F_sup hl hw.valid, (tLeft_exact _).sub_inf]
  · intro B F le
    exact (g.layers le_self_add hw).mono (core hk hv F) (core hk hv B) (anti hk hv le)
  · intro B F le
    exact inf_le_inf ((tRight _).sub_mono (anti hk hv le)) le_rfl
  · intro Y hy B
    rw [jet_gap hl hw (core hk hv B) hy, rkK]
    ring
  · intro Y hy B
    rw [cyl_gap hl (hw.mono (add_le_add_right hy _)), rkK]
    ring
  · intro Y Z B F le hf
    have sub := add_le_add_right le H
    rw [← add_assoc] at sub ⊢
    have h₀ : D (H+Y+Z) C ≤ D H C := danti (le_trans le_self_add le_self_add)
    rw [inf_comm (column (K F)), inf_sup_assoc_of_le _ h₀]
    refine le_inf (inf_le_left.trans inf_le_right) ?_
    refine le_trans ?_ (first_padded hl hk (hw.mono sub) hv (pad hf))
    refine le_inf ?_ inf_le_right
    rw [← (g.lift hw).restrict (core hk hv B) sub]
    exact inf_le_left.trans (inf_le_left.trans le_sup_left)

theorem second (hl : Setup l s) (hk : Setup k s)
    (hw : p.Fits w (H+X)) (hv : 0 ≤ v) (pad : HasPadding k) (h : SecondRect X A E) :
    column (K E) ⊓ D H C ≤ jet l s p w (H+X) C (K A) :=
  ((laws hl hk hw hv pad).second h).trans
    (sup_le inf_le_left ((hl.genericLaws.lift hw).den_le (core hk hv A)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Rect

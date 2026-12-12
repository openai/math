module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.VaryingTemplates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProductTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitches
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Gauge

/-!
# Proof of cold wire law

Adaptation of Conjecture.Template.Close.Seal. Reuses Conjecture.Fermi.Spec.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis Circuit ExteriorCost Tensor.Flat
open MeasureTheory Filter Topology ProbabilityTheory

/-! ### Gaussian identities -/

lemma normalCall_eq {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    normalCall (c * a^2) = gaussianCall (a * Real.sqrt c) := by
  have e : (gaussianReal 0 1).map (a * Real.sqrt c * ·) =
      gaussianReal 0 (c * a^2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    simp [mul_pow,Real.sq_sqrt hc,mul_comm]
  funext s
  rw [normalCall, gaussianCall, ← e, integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun _ => max_comm ..)

private lemma normalCall_bid {c : ℝ} (hc : 0 ≤ c) (a b s : ℝ) :
    normalCall (c * (a-b)^2) s =
      ∫ x : ℝ, max ((b-a)*x - s) 0 ∂gaussianReal 0 c.toNNReal := by
  have e : (gaussianReal 0 c.toNNReal).map ((b-a) * ·) =
      gaussianReal 0 (c * (a-b)^2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, Real.coe_toNNReal c hc]
    change (b-a)^2 * c = _
    ring
  rw [normalCall, ← e, integral_map (by fun_prop) (by fun_prop)]

private lemma ink (c a r : ℝ) :
    Integrable (fun x => r + a*x) (gaussianReal 0 c.toNNReal) :=
  (integrable_const _).add (((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).const_mul _)

lemma normalBid_eq {c : ℝ} (hc : 0 ≤ c) (a b r s : ℝ) :
    normalBid c a b r s = r + normalCall (c * (a-b)^2) (r-s) := by
  rw [← sub_eq_iff_eq_add', normalBid, normalCall_bid hc]
  have h : (∫ x, r + a*x ∂gaussianReal 0 c.toNNReal) = r := by
    rw [integral_add, integral_const_mul, integral_id_gaussianReal]
    · simp
    · exact integrable_const _
    · simpa using ink c a 0
  conv_lhs => rhs; rw [← h]
  rw [← integral_sub]
  · exact integral_congr_ae (.of_forall fun x => by dsimp; grind)
  · exact (ink ..).sup (ink ..)
  · exact ink ..

/-! ### A ExteriorCost switch -/

open GHZ (tendsto_outer)
open GHZ.OBin

variable {ι : Type} {m : ValuedScale ι}

private def fork (X : Safe m) (a u : Drop m) : Booth (a.wire X) (u.wire X) where
  bin i := bin (X i) (a.seq i * m.step i) (u.seq i * m.step i)
  rad := (a.cap.bothMax u.cap).of_le fun i => by
    refine (div_le_div_of_nonneg_right (rad ..) (m.step_pos i).le).trans ?_
    rw [← max_div_div_right (m.step_pos i).le,
      Track.abs_shift_step, Track.abs_shift_step]
  sites := (Cap.const 4).of_le fun _ =>
    (PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add (atom_sites_card ..) (atom_sites_card ..))

class ColdSwitchLaws : Prop extends OperatorBounds, PresentationLaws where
  coldFermi : ExteriorCost.SwitchLimit

theorem ColdSwitchLaws.of_prerequisites [OperatorBounds] [PresentationLaws] (h : ExteriorCost.SwitchLimit) : ColdSwitchLaws :=
  { coldFermi := h }

namespace ColdModel.RealizesProfiles

variable [ColdSwitchLaws] {b : ColdModel m} {v : ι → Profile} (h : b.RealizesProfiles v)
variable {X : Safe m} {c : ℝ} (hc : X.HasRate c)
include h hc

lemma call_wire (a u : Drop m) (r : ℝ) :
    call (b.screen.display (a.wire X)) (b.screen.display (u.wire X)) r =
      liftH (gaussianCall ((u.lim-a.lim) * Real.sqrt c) r) := by
  refine (h.call_lit (Track.lit_wire X _ _) (Track.lit_wire X _ _)
    (fork X a u) (tendsto_const_nhds (x := r))).trans
      ((b.trim_outer (a := fun i => (fork X a u).ice (v i) i (b.side i) r)).mpr ?_)
  apply tendsto_outer (f := fun p => switchCost (v p.1) (X p.1) (b.side p.1) p.2
    (m.step p.1 * a.seq p.1) (m.step p.1 * u.seq p.1) r -
      p.2 * Real.log (Fintype.card (X p.1)))
  · have t (d : Side) := ColdSwitchLaws.coldFermi h.tight h.conic X d r (.of_forall m.step_pos)
      m.step_zero hc a.tends u.tends
    intro s hs
    refine (((t .east).eventually hs).and ((t .west).eventually hs)).mono fun p k => ?_
    dsimp
    cases b.side p.1
    · exact k.1
    · exact k.2
  · intro i
    dsimp
    rw [mul_comm _ (a.seq i), mul_comm _ (u.seq i)]
    exact tower (X i) _ _ (h.tight i) _ _

private lemma thin (a u : Drop m) :
    Thin (b.screen.display (a.wire X)) (b.screen.display (u.wire X)) :=
  ⟨_,integrableOn_gaussianCall _,fun _ _ => (h.call_wire hc a u _).le⟩

lemma sharp_wire (a : Drop m) : b.screen.Sharp (a.wire X) := by
  apply Screen.sharp_wire
  rw [Screen.InFrame, ← Track.showOn_wire_zero]
  exact ⟨thin h hc (.fixed 0) a, thin h hc a (.fixed 0)⟩

lemma cell_call_wire (a u : Drop m) :
    call (b.screen.cell (a.wire X)) (b.screen.cell (u.wire X)) =
      gaussianCall ((u.lim-a.lim) * Real.sqrt c) := by
  funext r
  apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm b.screen.C.ultra)).injective
  rw [Zone.liftH_call,(h.sharp_wire hc a).val,(h.sharp_wire hc u).val,h.call_wire hc]

lemma cell_d_wire (a u : Drop m) :
    dist (b.screen.cell (a.wire X)) (b.screen.cell (u.wire X)) ^ 2 =
      c * (a.lim-u.lim)^2 := by
  rw [Priced.dist_sq,integral_add (integrable_call ..) (integrable_call ..),
    h.cell_call_wire hc,h.cell_call_wire hc,integral_gaussianCall,integral_gaussianCall]
  rw [mul_pow,mul_pow, Real.sq_sqrt hc.nonneg]
  ring

private lemma pack {Y : Safe m} {d : ℝ} (hd : Y.HasRate d) (a : Drop m) :
    b.screen.cell (a.wire X) ⊠ b.screen.cell (a.wire Y) =
      b.screen.cell (a.wire (X ◇ Y)) :=
  Zone.ext (((h.sharp_wire hc _).val_prod (h.sharp_wire hd _)).trans
    ((b.screen.display_wire_prod ..).trans (h.sharp_wire (hc.pair hd) a).val.symm))

lemma balanced_wire (a : Drop m) :
    Balanced (hallO _ _) (b.screen.cell (a.wire X)) := by
  rw [Circuit.Balanced, ← Screen.cell_zero]
  change dist (b.screen.cell ((Drop.fixed 0).wire X) ⊠ _) _ ^ 2 = _
  rw [h.pack hc hc, h.pack hc hc, h.cell_d_wire (hc.pair hc),
    h.cell_d_wire hc (.fixed 0)]
  ring

omit h hc in
private lemma show_shift (x : Track X) (s : Drop m) :
    b.screen.display (x.shift s.seq) = shift (b.screen.display x) s.lim :=
  Track.lat_shift b.C (b.screen.play x) (s.tends.comp b.follows)

omit h hc in
private lemma vol_wire (a : Drop m) : vol (b.screen.display (a.wire X)) = 0 :=
  (Track.lit_wire X a.seq a.cap).vol_showOn _

private lemma wire_join (a u r s : Drop m) :
    vol (b.screen.display ((a.wire X).shift r.seq) ⊔
        shift (b.screen.display ((u.wire X).shift s.seq)) (-0)) =
      liftH (normalBid c a.lim u.lim r.lim s.lim) := by
  rw [neg_zero,shift_zero,show_shift,show_shift,sup_comm,normalBid_eq hc.nonneg,
    sub_sq_comm,normalCall_eq hc.nonneg,map_add, ← h.call_wire hc, ← sub_eq_iff_eq_add']
  rw [← call_shift_right, ← zero_add r.lim, ← call_shift_left,zero_add,call_zero,gap,
    vol_shift_of_origin (zeroPt ..), vol_wire, zero_add]

private lemma actual (a u r s : Drop m)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun p => d.quoteAt p.1 (b.C.wheel p) 0)
      b.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim)) :=
  trim_tendsto_iff.mp ((d.play b.screen).vol_bid _ (tendsto_const_nhds (x := 0))
    |>.symm.trans (h.wire_join hc ..))

omit h hc [ColdSwitchLaws] in
private lemma rat (a r : Drop m) (i) :
    InMat ⊥ ((((a.wire X).shift r.seq).tile i).gen.mat) :=
  (Track.lit_wire X a.seq a.cap i).rat

private lemma scored (a u r s : Drop m)
    (d : Booth ((a.wire X).shift r.seq) ((u.wire X).shift s.seq)) :
    Tendsto (fun i => d.ice (v i) i (b.side i) 0)
      m.U (𝓝 (normalBid c a.lim u.lim r.lim s.lim)) :=
  b.trim_outer.mp ((h.melts.join_showAt (rat a r) (rat u s) d
    (tendsto_const_nhds (x := 0))).symm.trans (h.wire_join hc ..))

omit hc in
theorem drift : VaryingWireLaw b v where
  actual hX := h.actual hX
  scored hX := h.scored hX
  normal hc a u r s :=
    ⟨(ink ..).sup (ink ..), normalBid_eq hc a u r s, normalCall_bid hc ..⟩
  sharp hX := h.sharp_wire hX
  displacement hX a u := by
    refine ⟨?_, ?_,integrable_call ..,h.cell_d_wire hX a u⟩
    · apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm b.screen.C.ultra)).injective
      rw [Zone.liftH_vol,(h.sharp_wire hX a).val,vol_wire,map_zero]
    · rw [h.cell_call_wire hX,sub_sq_comm,normalCall_eq hX.nonneg]
  centered hX := h.balanced_wire hX
  tensor hX hY a := ⟨hX.pair hY,h.pack hX hY a⟩
  empty a := by
    refine ⟨Safe.hasRate_unit,?_⟩
    rw [← Screen.cell_zero, ← dist_eq_zero, ← sq_eq_zero_iff,
      h.cell_d_wire Safe.hasRate_unit a (.fixed 0), zero_mul]

end ColdModel.RealizesProfiles

theorem ColdWireLaws.of_prerequisites [ColdSwitchLaws] : ColdWireLaws :=
  ⟨inferInstance,fun _ _ h => { h.V.drift with }⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

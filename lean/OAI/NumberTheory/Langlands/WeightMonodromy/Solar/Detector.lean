module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Shoot
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Joint
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Lamp
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Audit

/-!
# Detector invoices

Manuscript change: instead of the general oscillation method we
implement a two-column detector for this special blade seed. The
elementary upgrade terminal is assembled using `Offer.detector`;
read-price lemmas certify the local revenue and pay booster. Finally
we tile the receipt to certify harvest.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

namespace Aim

variable {b : Blade} (g : Aim b)

def tower (T : ℝ) (t : Tilt) (c : ℝ) : Widget where
  mark := g.S*T
  lens := .cons (g.detector T t) .nil
  credit := c

def live (T d : ℝ) := g.tower T 0 (g.anchor T d)

def paid (T d : ℝ) (o : Offer b) (t : Tilt) :=
  g.tower T t (g.anchor T d + o.offset T)

lemma valid_tower (T : ℝ) {t : Tilt} (safe : t.Safe) (drop : 0 ≤ t.drop) (c) :
    (g.tower T t c).Valid (fun z => g.scan t (lens T z)) := by
  unfold Widget.Valid tower
  constructor
  · rw [Lens.valid_cons, Widget.line]
    change (_ ∧ _ < g.S * T * 0) ∧ _
    rw [mul_zero]
    exact ⟨⟨g.detector_valid T safe, g.detector_zero T safe drop⟩, Lens.valid_nil _⟩
  · funext z
    rw [Lens.profile_cons, Lens.profile_nil, detector_profile, Widget.line, scan, lens_fst,
      mul_neg, neg_neg, max_comm, ← mul_assoc]

lemma share (d T u k : ℝ) :
    Widget.share d 0 (-(u*T)+g.S*T)
      (fun z => k * b.pulse z.snd)
      (fun z => -(u*T)*z.fst + g.scan 0 (lens T z)) =
      ∫ z, g.gain u k (lens T z) ∂beta d := by
  unfold Widget.share
  congr 1
  funext z
  dsimp only
  rw [gain, lens_fst, lens_snd, zero_mul, add_comm _ (g.scan ..),
    max_comm (k*_), max_comm 0]
  ring_nf

lemma spend (d T : ℝ) (t : Tilt) :
    Widget.spend d (fun z => g.S*T*z.fst + g.S * b.pulse z.snd)
      (fun z => g.scan t (lens T z)) =
      ∫ z, g.upgrade t (lens T z) ∂beta d := by
  unfold Widget.spend
  congr 1
  funext z
  rw [upgrade, lens_fst, lens_snd, ← max_sub_sub_right, sub_self]
  ring_nf

section
variable {K I : Type} [Field K] [Fintype I]
  [ReadAPI] [SheetAPI] [ChordAPI]
  {p : Price Space K} {τ} (hp : p.MetricLaw τ) (hs : τ.side = 0)
  {y : I → K} (hy : ∀ i, τ.abs (y i) ≤ 1)
  {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
include hp hs hy hT hd
variable {g}

lemma Calibration.sales [Nonempty I] [ConnectAPI] {ε u k}
    (cal : g.Calibration T d ε u k) (hu : u ≤ g.S) (hk : 0 ≤ k) :
    rev p (u*T) ((b.lamp k).draw d y) ((g.live T d).draw d y) ≤
      ↑(((u/2-k)*b.power + ε)/T) := by
  unfold live
  refine (Widget.revenue hp hs hd (b.valid_lamp hk)
    (g.valid_tower T Tilt.safe_zero (le_refl 0) _) hy rfl
    (mul_le_mul_of_nonneg_right hu hT.le)).trans ?_
  simp only [tower, share, Blade.lamp, EReal.coe_le_coe_iff]
  rw [sub_le_iff_le_add', sub_le_iff_le_add', ← add_assoc, add_comm (k*_)]
  exact cal

lemma Clear.booster {o U l ε χ t} (h : g.Clear o U l ε χ T d t) (he : 0 < ε) :
    Boost p (last (g.S*T) ((b.lamp g.S).draw d y))
      ((g.paid T d o t).draw d y)
      ((g.S*b.power/2 + b.fee o.L / o.M + ε)/T) := by
  rw [← Widget.draw_jump, paid]
  refine (Widget.boost hp hs hd ((b.valid_lamp g.S_pos.le).jump (g.S*T))
    (g.valid_tower T h.safe h.drop _) (add_zero _) hy).mono ?_
  rw [spend]
  dsimp only [Widget.jump, tower, Blade.lamp]
  rw [add_div _ ε, show g.S * b.power / 2 = g.S/2*b.power by ring]
  refine le_add_of_le_of_nonneg ?_ (div_pos he hT).le
  linarith only [h.upgrade]

end

lemma tower_sites (T d : ℝ) (z) (hz : z ∈ (g.live T d).lens.sites) :
    ∃ a ∈ g.pointers, a.loc T = z := by
  have aux (l : List Arm) (h : z ∈ (g.stack T 0 l).sites) :
      ∃ a ∈ g.pointers, a.loc T = z := by
    induction l with
    | nil =>
        simp [stack, start, Mask.sites, Clause.sites, Clause.endpoints] at h
        exact ⟨g.inlet, by simp [pointers], h.symm⟩
    | cons i l ih =>
        simp only [stack, Mask.sites, List.mem_append] at h
        rcases h with h|h
        · exact ih h
        simp [Aim.add, Clause.sites, Clause.endpoints] at h
        rcases h with h|h|h
        · exact ⟨g.tip i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,Arm.mem_all i,rfl⟩))), h.symm⟩
        · exact ⟨_, by simp [pointers], h.symm⟩
        · exact ⟨_, by simp [pointers], h.symm⟩
  apply aux Arm.all
  simpa [live, tower, detector] using hz

def Short (i : Index) := ∀ a ∈ g.pointers, ‖pt 0 a.z‖ ≤ Real.sqrt i.s

lemma short_eventually : ∀ᶠ i in omega.f, g.Short i := by
  refine (eventually_all_finite g.pointers.finite_toSet).mpr ?_
  intro a _
  exact (Real.tendsto_sqrt_atTop.comp tendsto_s).eventually (eventually_ge_atTop _)

variable {R I : Type} [CommRing R] [Finite I]

variable {g}

lemma post {t U i} (short : g.Short i) (ht : 0 < t)
    (hm : U ≤ g.m) (d) (y : I → R) :
    Outpost i U g.S t ((g.live (i.s*t) d).draw d y) := by
  intro z hz
  rcases Widget.support_draw _ _ _ z hz with rfl | h
  · refine ⟨_, ⟨mul_le_mul_of_nonneg_right (hm.trans g.m_lt.le) ht.le, le_rfl⟩, ?_⟩
    simp [live, tower, mul_left_comm g.S, Real.sqrt_nonneg]
  · obtain ⟨a,ha,rfl⟩ := g.tower_sites _ _ z h
    obtain ⟨l,u⟩ := g.run_span ha
    refine ⟨a.run * t, ⟨?_, ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_right (hm.trans l) ht.le
    · exact mul_le_mul_of_nonneg_right u ht.le
    change ‖pt (i.s*t*a.run - i.s*(a.run*t)) (a.z-0)‖ ≤ _
    rw [mul_assoc, mul_comm t, sub_self, sub_zero]
    exact short a ha

variable (g) in
lemma tower_draw (T t c d) (y : I → R) :
    (g.tower T t c).draw d y =
      (label (pt (g.S*T) 0) id * ((g.detector T t).sheet d y).shift (-c)).shift
        (-(g.S*T*logCard I)) := by
  simp only [tower, Widget.draw, Widget.raw, Lens.sheet_cons, Lens.sheet_nil, mul_one,
    Sheet.mul_shift, Sheet.shift_shift, neg_add]

lemma Clear.towerStamp [Nonempty I] {o U l ε t T d}
    (h : g.Clear o U l ε ((Nat.card I : ℝ)⁻¹) T d t) {m : RingSeminorm R}
    (hm : m 1 ≤ 1) {y : I → R} (hy : ∀ i, m (y i) ≤ Real.exp o.L) :
    Stamp (o.M*d) (peak m) ((g.live T d).draw d y) ((g.paid T d o t).draw d y) 1 := by
  rw [live, paid, tower_draw, tower_draw]
  rw [← mul_inv_cancel₀ (by exact_mod_cast Nat.card_pos.ne' : (Nat.card I : ℝ) ≠ 0)]
  exact ((Stamp.label hm _ id).mul (h.stamp _ (le_trans (peak_one _).le hm) _
    (peak_le _ hy))).move _

end Aim

variable [PolygonAPI] [SheetAPI] [ReadAPI] [ChordAPI] [ConnectAPI] [SensorAPI]
variable {R V : Type} [CommRing R] {A : Lab finiteKit}
variable {O : Office R V} {y : A → R} {L : ℝ}

namespace Shoot

variable (hy : Shoot O A y L)

def offer (b : Blade) : Offer b := ⟨L,O.mass,hy.nonneg,O.mass_pos⟩

lemma receipt {b} {l U ε} (hl : 0 < l) (hU : l < U) (he : 0 < ε)
    {g : Aim b} {t} (ht : 0 < t) {i : Index} (short : g.Short i)
    {w} (h : g.Clear (hy.offer b) U l ε (Nat.card A : ℝ)⁻¹ (i.s*t) i.b w) :
    ∃ r p, Receipt O (b.series A y) b.power (b.fee L) l U ε g.S t i r p := by
  let := Fintype.ofFinite A
  have hT := mul_pos i.s_pos ht
  refine ⟨_, _, receipt_pack O (b.reel A y) ht (hy.route b).nonneg hl
    (fun _ => b.play_zero ..) (h.towerStamp O.one hy.house)
      (Aim.post short ht ((le_add_of_nonneg_right (by norm_num)).trans h.span) _ _) ?_ ?_⟩
  · intro w
    rw [Blade.reel, Widget.burn, Widget.burn]
    exact Aim.Clear.booster (O.star.T.law i w) (O.star.T.side i w)
      (hy.abs_le O.base i w) hT i.b_pos h he
  · intro u k step j w
    rw [Blade.reel, Widget.burn, Widget.burn]
    apply Aim.Calibration.sales ((O j).T.law i w) ((O j).T.side i w)
      (hy.abs_le j i w) hT i.b_pos
    · rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [h.far, h.near, h.edge]
    · have hs := h.span.trans g.m_lt.le
      rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [hl,hU,hs]
    · rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [hl.le,hl.le,le_rfl]

include hy

lemma harvest [BetaAPI] (b : Blade) :
    Harvest O (b.series A y) b.power (b.fee L) := by
  intro l U ε hl hU he
  have hc : 0 < (Nat.card A : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.card_pos)
  let o := hy.offer b
  filter_upwards [o.detector hl hU.le he hc]
  rintro _ ⟨g,rfl,hg⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  have clear := omega_of_nb ((tendsto_zoom.atTop_mul_const ht).eventually hg)
  filter_upwards [g.short_eventually, clear]
  rintro i hi ⟨_,h⟩
  exact hy.receipt hl hU he ht hi h

end Shoot

public theorem detector [BetaAPI] : DetectorAPI where
  blade o _ _ hy b := o.admitted (hy.route b) (hy.harvest b)
    (by intro j t _; rw [Ticket.pt, Blade.play]; rfl)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

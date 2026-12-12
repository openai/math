module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ActiveCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.IteratedSplitting

/-!
# Active fee formula via Grid transport
Also an API for the proof of Estimates Theorem 5.2.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand Grid

namespace Station

variable {Ω I : Type} [Digit] [Stove] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
  {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ} {b : ℝ}

lemma conj_dial [Finite I] (x : ComplexBand B t I) (r) : (x.dial r).conj = x.conj.dial r := by
  classical
  let := Fintype.ofFinite I
  exact act_dial (.of_forall fun _ => isUnit_conjMatrix I) x r

namespace Ready

variable (h : S.Ready P σ)
include h

lemma node_in {p} (hp : In S.N p) : S.Inside (S.W.node p) :=
  S.const_unit p ▸ (h.bright_const hp).toInside

lemma conj_bulb [Finite I] (b) : (S.bulb I b).conj = S.bulb I b := by
  rw [bulb, projectedFlagBand, conj_sup, h.conj_bottom, conj_dial, h.conj_top]

lemma conj_veil [Finite I] (b) : (S.veil I b).conj = S.veil I b := by
  rw [veil, hood, conj_inf, conj_dial, h.conj_top, h.conj_bottom]

lemma hot_le (b) : hot S.K S.W b ≤ algebraMap ℝ _ (2 * t.width) := by
  have i := in_one_one h.size
  refine (D_mono_left ((h.node_in i).mx.real.dial_le (S.rate_nonneg b)) _).trans_eq ?_
  rw [h.toCore.D i (in_zero _), mul_comm 2]
  norm_num

omit [B.VanishingBatch] in
lemma fee_pos : 0 < 2 * t.width := mul_pos (by norm_num) h.width

lemma hot_read (b) : hot S.K S.W b = algebraMap ℝ _ (2 * t.width * S.eta b) := by
  rw [eta, mul_div_cancel₀ _ h.fee_pos.ne']
  exact trim_bounded ((map_zero _).trans_le (D_nonneg ..)) (h.hot_le b)

lemma eta_nonneg (b) : 0 ≤ S.eta b := by
  rw [← mul_le_mul_iff_right₀ h.fee_pos, ← (algebraMap_strictMono (Ht B.U)).le_iff_le,
    ← h.hot_read, mul_zero, map_zero]
  exact D_nonneg ..

lemma eta_le (b) : S.eta b ≤ 1 := by
  rw [← mul_le_mul_iff_right₀ h.fee_pos, ← (algebraMap_strictMono (Ht B.U)).le_iff_le,
    ← h.hot_read, mul_one]
  exact h.hot_le b

lemma eta_anti : Antitone S.eta := by
  intro a b le
  rw [← mul_le_mul_iff_right₀ h.fee_pos, ← (algebraMap_strictMono (Ht B.U)).le_iff_le,
    ← h.hot_read, ← h.hot_read]
  exact D_mono_left ((h.node_in (in_one_one h.size)).mx.real.dial_anti (S.rate_mono le)) _

end Ready

def hue (S : Station B t) (b) (i) := S.reachHt (S.W.node i ⊓ S.bulb Unit b)

namespace Ready

variable (h : S.Ready P σ)
include h

lemma hue_bottom (b) : S.hue b (Grid.bottom S.N) = 0 := by
  have : S.W.node (Grid.bottom S.N) = S.bottom Unit := (S.const_unit _).symm
  rw [hue, this, inf_eq_left.mpr (h.bulb_in b).lo, reachHt, sub_self]

lemma hue_swap {i} (hi : In S.N i) (b) : S.hue b i.swap = S.hue b i := by
  unfold hue reachHt
  rw [← length_conj (S.W.node i ⊓ _), conj_inf, h.conj hi, h.conj_bulb]

end Ready

variable [StateSpace.DialLaw]

namespace Pitched

variable (h : S.Pitched P σ) (b0 : S.Calm b)
include h b0

lemma hue_split {x y} (hi : In S.N (x,y)) :
    S.hue b (x,y) = S.hue b (x,-(S.N:ℤ)) + S.hue b (y,-(S.N:ℤ)) := by
  let z := -(S.N:ℤ)
  have i : In S.N (x,z) := ⟨hi.1,base_mem⟩
  have j : In S.N (z,y) := ⟨base_mem,hi.2⟩
  have inf : (x,z) ⊓ (z,y) = Grid.bottom S.N :=
    Prod.ext (inf_eq_right.mpr hi.1.1) (inf_eq_left.mpr hi.2.1)
  have sup : (x,z) ⊔ (z,y) = (x,y) :=
    Prod.ext (sup_eq_left.mpr hi.1.1) (sup_eq_right.mpr hi.2.1)
  change _ = _ + S.hue b (z,y).swap
  rw [← zero_add (S.hue b (x,y)), ← h.toReady.hue_bottom b, h.toReady.hue_swap j]
  unfold hue reachHt
  rw [← inf, ← sup, ← h.meet i j, ← h.join i j,
    ((h.toReady.current_prism b0).proj_sup (h.toReady.node_in i) (h.toReady.node_in j)).1]
  rw [show ∀ a b c : ComplexBand B t Unit, (a ⊓ b) ⊓ c = a ⊓ c ⊓ (b ⊓ c) from
    fun _ _ _ => by rw [inf_inf_inf_comm, inf_idem]]
  rw [sub_add_sub_comm, valuation, sub_add_sub_comm (S.W.node (x,z) ⊓ _).length]

lemma hue_defect {i j} (hi : In S.N i) (hj : In S.N j) (le : i ≤ j) :
    ((S.W.node j).dial (S.rate b)).D (S.W.node i) = S.hue b j - S.hue b i :=
  (h.toReady.splinter b0).defect (S.rate_knob b0.pos) (h.toReady.node_in hi)
    (h.toReady.node_in hj) (h.toCore.mono hi hj le)

lemma hue_center : S.hue b (1,-(S.N:ℤ)) - S.hue b (0,-(S.N:ℤ)) =
    algebraMap ℝ _ (t.width * S.eta b) := by
  have i := in_zero S.N
  have j := in_one_one h.size
  have eq : hot S.K S.W b = _ := h.hue_defect b0 i j ⟨zero_le_one,zero_le_one⟩
  rw [h.toReady.hot_read, h.hue_split b0 i, h.hue_split b0 j,
    mul_assoc, two_mul, map_add, add_sub_add_comm] at eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact (add_lt_add lt lt).ne eq.symm
  · exact (add_lt_add lt lt).ne eq

lemma hue_right {x : ℤ} (lo : -(S.N:ℤ) ≤ x) (hi : x < S.N) :
    S.hue b (x+1,-(S.N:ℤ)) - S.hue b (x,-(S.N:ℤ)) =
      algebraMap ℝ _ (t.width * S.eta b) := by
  have i : In S.N (x,0) := ⟨⟨lo,hi.le⟩,(in_zero S.N).2⟩
  have j : In S.N (x+1,0) := ⟨by dsimp; omega,i.2⟩
  have i' : In S.N (0,x) := i.swap
  have j' : In S.N (1,x) := ⟨(in_one_one h.size).1,i.1⟩
  have ei : along (x,0) (-x) = (0,x) := by ext <;> simp [along]
  have ej : along (x+1,0) (-x) = (1,x) := by ext <;> simp [along]
  have sweep := h.built.transport_along j i (ej.symm ▸ j') (ei.symm ▸ i') (S.rate b) ⟨1,by
    filter_upwards [(S.rate_knob b0.pos).grows.eventually (eventually_ge_atTop 0),
      (S.rate_knob b0.pos).high b0.small] with _ e f
    rwa [abs_of_nonneg e, one_mul, ← Real.rpow_one (S.K.height _)]⟩
  rwa [ej, ei, h.hue_defect b0 i j ⟨by simp,le_rfl⟩, h.hue_defect b0 i' j' ⟨zero_le_one,le_rfl⟩,
    h.hue_split b0 i, h.hue_split b0 j, add_sub_add_right_eq_sub,
    h.hue_split b0 i', h.hue_split b0 j', add_sub_add_right_eq_sub, h.hue_center b0] at sweep

lemma hue_base {x : ℤ} (lo : -(S.N:ℤ) ≤ x) (hi : x ≤ S.N) :
    S.hue b (x,-(S.N:ℤ)) =
      algebraMap ℝ _ (t.width * S.eta b * (x + (S.N : ℝ))) := by
  induction x, lo using Int.leInduction with
  | base =>
      simp only [Int.cast_neg, Int.cast_natCast, neg_add_cancel, mul_zero, map_zero]
      exact h.toReady.hue_bottom b
  | succ x low ih =>
      rw [sub_eq_iff_eq_add.mp (h.hue_right b0 low (by omega)), ih (by omega),
        ← map_add, Int.cast_add, Int.cast_one]
      congr 1
      ring

lemma hue_formula {p} (hp : In S.N p) :
    S.hue b p = algebraMap ℝ _ (t.width * S.eta b * (p.1 + (p.2 : ℝ) + 2 * S.N)) := by
  rw [h.hue_split b0 hp, h.hue_base b0 hp.1.1 hp.1.2, h.hue_base b0 hp.2.1 hp.2.2,
    ← map_add]
  congr 1
  ring

omit b0

lemma node_colored {p} (hp : In S.N p) :
    S.Colored (S.W.node p) (p.1 + (p.2 : ℝ) + 2 * S.N) where
  toInside := h.toReady.node_in hp
  active b0 := h.hue_formula b0 hp
  reach := by
    rw [reachHt, bottom, const_unit, h.toCore.length_sub hp base_in]
    simp only [total]
    congr 2
    push_cast
    ring

omit h [StateSpace.DialLaw] in
lemma reach_family [Fintype I] (x : I → ComplexBand B t Unit) :
    S.reachHt (cfamily x) = ∑ i, S.reachHt (x i) := by
  simp only [reachHt, bottom, S.const_unit]
  rw [Station.const, length_cfamily, length_cfamily]
  rw [Finset.sum_sub_distrib]

variable [Fintype I]

lemma family_colored {d : I → ℤ × ℤ} (hd : ∀ i, In S.N (d i)) :
    S.Colored (cfamily fun i => S.W.node (d i)) (∑ i, ((d i).1 + ((d i).2 : ℝ) + 2 * S.N)) where
  toInside := (h.toReady.bright_family hd).toInside
  reach := by
    rw [reach_family, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (h.node_colored (hd i)).reach)
  active b0 := by
    rw [bulb_many, ← cfamily_inf, reach_family, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (h.node_colored (hd i)).active b0)

lemma rim_colored (s) {d : I → ℤ} (hd : InScale S.N d) :
    S.Colored (S.rim s d) (Fintype.card I * (S.N : ℝ) + ∑ i, (d i : ℝ)) := by
  refine (congrArg (S.Colored (S.rim s d)) ?_).mp
    (h.family_colored fun i => side_in s (hd i) base_mem)
  cases s <;> simp [Side.pair, Finset.sum_add_distrib] <;> ring

end Pitched

section
omit [StateSpace.DialLaw]

variable [Fintype I] [DecidableEq I] {g : Matrix I I (UltraGerm B.U ℂ)} {x : ComplexBand B t I}

lemma jack_dial (hg : IsUnit g) (x : ComplexBand B t I) (r) :
    actByGerm g (x.dial r) = (actByGerm g x).dial r := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg, jack_flicker hg, wire_dial (isUnit_flicker.mp hg)]

namespace Ready

variable (h : S.Ready P σ)
include h

lemma jack_bulb (c : Clear S.K g) (b) : actByGerm g (S.bulb I b) = S.bulb I b := by
  rw [bulb, projectedFlagBand, (actByGerm g).map_sup, jack_dial c.unit, h.jack_bottom c, h.jack_top c]

lemma jack_veil (c : Clear S.K g) (b) : actByGerm g (S.veil I b) = S.veil I b := by
  rw [veil, hood, (actByGerm g).map_inf, jack_dial c.unit, h.jack_bottom c, h.jack_top c]

lemma jack_reach (c : Clear S.K g) (x : ComplexBand B t I) :
    S.reachHt (actByGerm g x) = S.reachHt x := by
  rw [reachHt, ← h.jack_bottom c, reachHt]
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker c.unit, jack_flicker c.unit, length_wire (isUnit_flicker.mp c.unit),
    length_wire (isUnit_flicker.mp c.unit)]
  abel

lemma colored_jack (c : Clear S.K g) {r} (hx : S.Colored x r) :
    S.Colored (actByGerm g x) r where
  toInside := h.inside_jack c hx.toInside
  reach := by rw [h.jack_reach c, hx.reach]
  active b0 := by rw [← h.jack_bulb c, ← (actByGerm g).map_inf, h.jack_reach c, hx.active b0]

end Ready
end

lemma Ready.slot_colored [Finite I] (h : S.Ready P σ)
    {x : ComplexBand B t I} {r} (hx : S.Colored x r)
    {ξ} (g : Generic S.K S.N S.W ξ) (j) :
    S.reachHt (x ⊓ S.slot I ξ j) = algebraMap ℝ _ (t.width * S.slotCosts ξ j * r) := by
  fin_cases j
  · exact hx.active (calm_s g)
  · have eq := (h.prism_s g).reach (hx.toInside.inf (h.bulb_in ξ.a))
    rw [inf_assoc, inf_eq_right.mpr (h.bulb_anti ξ.le), inf_assoc,
      hx.active (calm_s g), hx.active (calm_a g)] at eq
    change _ = algebraMap ℝ _ (t.width * (S.eta ξ.a - S.eta ξ.s) * r)
    rw [mul_sub, sub_mul, map_sub, eq, add_sub_cancel_left]
    rfl
  · have eq := (h.prism_a g).reach hx.toInside
    rw [hx.reach, hx.active (calm_a g)] at eq
    change _ = algebraMap ℝ _ (t.width * (1 - S.eta ξ.a) * r)
    rw [mul_sub, mul_one, sub_mul, map_sub, eq, add_sub_cancel_left]
    rfl

namespace Pitched

variable (h : S.Pitched P σ)
include h

lemma face_colored [Fintype I] [DecidableEq I] (s) {F : Tape _ I} (hf : Fits S.N F) :
    S.Colored (S.face s F) (Fintype.card I * (S.N : ℝ) + ht F) := by
  obtain ⟨d,A,a,c⟩ := hf.clear S.K
  rw [h.toReady.read s hf a c, a.ht, Int.cast_sum]
  exact h.toReady.colored_jack c (h.rim_colored s (a.fits_iff.mp hf))

lemma palette [Fintype I] [DecidableEq I] : S.Palette I where
  line {d e} hd he := h.family_colored (d := fun i => (d i, e i)) fun i => ⟨hd i,he i⟩
  face := h.face_colored
  slot hx := h.toReady.slot_colored hx
  mirror b := ⟨h.toReady.conj_bulb b, h.toReady.conj_veil b⟩

lemma rainbow : S.Rainbow where
  hot_read := h.toReady.hot_read
  eta_nonneg := h.toReady.eta_nonneg
  eta_le := h.toReady.eta_le
  eta_anti := h.toReady.eta_anti
  node := h.node_colored
  palette _ _ _ := h.palette

end Pitched
end Station

theorem ActiveCostFormula.of_prerequisites [Stove] [StateSpace.DialLaw] : ActiveCostFormula where
  rainbow := fun h => h.rainbow

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Arena
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Target region geometry for High

For P7 tests-interpolation §P.7. W5 products paying for the activation
of the high marker. It suffices to use one target region throughout
the induction, open and carrying constant energy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Arena

open MT Analysis.Langlands.Square Slots Set MeasureTheory

/-- High activation parameters. -/
structure Target where
  i : Face
  drive : Cut
  home : Cut
  x : Angle → ℝ
  D : ℝ
  polar : Polar i drive home x D
  k : ℕ
  H : ℝ
  r : ℝ
  k_large : 1000 ≤ k
  H_pos : 0 < H
  r_pos : 0 < r

namespace Target

variable (p : Target)

abbrev wall : Cut := face p.i

def line (j : ℕ) : ℝ := 1/2 - j/(16*p.k : ℝ)
def tail (j : ℕ) : Cut := suffix p.i p.x p.k j

lemma mem_tail (j : ℕ) (a) : a ∈ p.tail j ↔ a ∈ p.wall ∧ p.line j ≤ p.x a := .rfl

def E := 2*p.r*p.H

def radialBand (r R : ℝ) := Ico (-Real.log R) (-Real.log r)

def target : Image := plate (radialBand p.r (2*p.r)) p.home p.H

def marker : Image :=
  plate (radialBand (p.r / (10^6*(p.k:ℝ))) (6*p.r)) p.drive (100*(p.k:ℝ)^3*p.H)

def tiny := p.r / (1000 * p.k)

def active (n : ℕ) : Set Xi := {z | z.2 ∈ Ioo (n*p.tiny) (4*p.r)}

def zone : Set Xi := {z | z.2 ∈ Ioo 0 (4*p.r) ∧ p.r / 4 < z.2 * (p.x z.1 + 1/2)}

def lit (I : Set Xi) (s : Cut) : Set Xi := {y | y.1 ∈ s ∧ (y.1,radius y) ∈ I}

/-- Illuminate at energy E. -/
def fill (I : Set Xi) (s : Cut) : Image :=
  (lit I s).indicator fun y => p.E / radius y

def fuel (n : ℕ) := p.fill (p.active n) p.drive
def test := p.fill p.zone p.wall
def left (j : ℕ) := p.fill p.zone (p.wall \ p.tail j)

lemma wall_sector : Sector p.i p.wall := sector_face _
lemma drive_sector : Sector p.i p.drive := p.polar.drive_sector
lemma home_sector : Sector p.i p.home := p.polar.home_sector
lemma D_ge : (1:ℝ) ≤ p.D := p.polar.D_ge
lemma D_pos : 0 < p.D := lt_of_lt_of_le zero_lt_one p.D_ge
lemma drive_neg {a} (ha : a ∈ p.drive) : p.x a + 1/2 ≤ 0 := by
  linarith [(abs_le.mp (p.polar.drive_coord a ha)).2]
lemma drive_lower {a} (ha : a ∈ p.drive) : -2 ≤ p.x a := by
  linarith [(abs_le.mp (p.polar.drive_coord a ha)).1]

lemma x_cont : Continuous p.x := by
  obtain ⟨b,c,e⟩ := p.polar.affine
  rw [funext e]
  exact (continuous_const.mul continuous_snd).add continuous_const

lemma E_pos : 0 < p.E := mul_pos (mul_pos (by norm_num) p.r_pos) p.H_pos
lemma k_ge : (1000:ℝ) ≤ p.k := by exact_mod_cast p.k_large
lemma k_pos : (0:ℝ) < p.k := lt_of_lt_of_le (by norm_num) p.k_ge

lemma tiny_pos : 0 < p.tiny := div_pos p.r_pos (mul_pos (by norm_num) p.k_pos)

lemma line_le (j) : p.line j ≤ 1/2 := sub_le_self _ (by positivity)

lemma tail_sector (j) : Sector p.i (p.tail j) := by
  obtain ⟨a,ha,h⟩ := p.polar.far
  have h₁ : p.line j ≤ p.x a := (p.line_le j).trans h
  obtain ⟨b,c,e⟩ := p.polar.affine
  have hc : Continuous (fun s => b*s + c) := (continuous_const.mul continuous_id).add continuous_const
  let I := Icc (-1:ℝ) 1 ∩ {s | p.line j ≤ b*s+c}
  have hi : IsCompact I := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  have hn : I.Nonempty := ⟨a.2,ha.2,h₁.trans_eq (e a)⟩
  obtain ⟨u,hu⟩ := hi.exists_isLeast hn
  obtain ⟨v,hv⟩ := hi.exists_isGreatest hn
  refine ⟨u,v,hu.1.1.1,hu.2 hv.1,hv.1.1.2,?_⟩
  ext z
  rw [mem_tail, e]
  constructor
  · intro hz
    have hz' : z.2 ∈ I := ⟨hz.1.2,hz.2⟩
    exact ⟨hz.1.1, hu.2 hz', hv.2 hz'⟩
  · rintro ⟨hz,h₁,h₂⟩
    refine ⟨⟨hz,hu.1.1.1.trans h₁,h₂.trans hv.1.1.2⟩,?_⟩
    rcases le_total 0 b with hb|hb
    · exact le_trans hu.1.2 (add_le_add_left (mul_le_mul_of_nonneg_left h₁ hb) _)
    · exact le_trans hv.1.2 (add_le_add_left (mul_le_mul_of_nonpos_left h₂ hb) _)

lemma zone_open : IsOpen p.zone :=
  (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt continuous_const (continuous_snd.mul
      ((p.x_cont.comp continuous_fst).add continuous_const)))

lemma active_open (n) : IsOpen (p.active n) := isOpen_Ioo.preimage continuous_snd

lemma mix {a b c : Angle} {r u v} (e : r+u = v)
    (e' : r*a.2 + u*b.2 = v*c.2) :
    r*p.x a + u*p.x b = v*p.x c := by
  obtain ⟨k,l,h⟩ := p.polar.affine
  simp_rw [h]
  linear_combination k * e' + l * e

lemma mem_radialBand {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (y : Xi) :
    y.2 ∈ radialBand r R ↔ radius y ∈ Ioc r R := by
  simp only [radialBand, radius, mem_Ico, mem_Ioc, ← Real.log_lt_iff_lt_exp hr,
    ← Real.le_log_iff_exp_le hR]
  grind

lemma target_frame : Frame p.target :=
  plate_frame measurableSet_Ico Ico_subset_Icc_self p.home_sector.meas _

lemma marker_frame : Frame p.marker :=
  plate_frame measurableSet_Ico Ico_subset_Icc_self p.drive_sector.meas _

variable {I : Set Xi} {s : Cut}

lemma lit_meas (hi : IsOpen I) (hs : MeasurableSet s) :
    MeasurableSet (lit I s) :=
  (hs.preimage measurable_fst).inter
    (hi.measurableSet.preimage (continuous_fst.prodMk continuous_radius).measurable)

lemma fill_meas (hi : IsOpen I) (hs : MeasurableSet s) :
    Measurable (p.fill I s) :=
  (measurable_const.div continuous_radius.measurable).indicator (lit_meas hi hs)

lemma fill_nonneg (I s y) : 0 ≤ p.fill I s y :=
  indicator_nonneg (fun z _ => div_nonneg p.E_pos.le (radius_pos z).le) y

lemma zone_radius_min {y : Xi} (hy : y ∈ lit p.zone p.wall) :
    p.r / (8*p.D) < radius y := by
  rw [div_lt_iff₀ (mul_pos (by norm_num) p.D_pos)]
  have h := (show p.r/4 < radius y * _ from hy.2.2).trans_le
    (mul_le_mul_of_nonneg_left
      (show p.x y.1 + 1/2 ≤ 2*p.D by linarith [p.polar.bound _ hy.1,p.D_ge])
      (radius_pos y).le)
  linarith

lemma G_pos {G : ℝ} (hG : 1000*p.D*p.H ≤ G) : 0 < G :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) p.D_pos) p.H_pos) hG

lemma test_le (y : Xi) : p.test y ≤ 1000*p.D*p.H := by
  rw [test, fill]
  by_cases hy : y ∈ lit p.zone p.wall
  · rw [indicator_of_mem hy, div_le_iff₀ (radius_pos _), E]
    have h := mul_le_mul_of_nonneg_left (p.zone_radius_min hy).le (p.G_pos le_rfl).le
    refine le_trans ?_ h
    have hd := p.D_pos
    field_simp
    have := mul_pos p.r_pos p.H_pos
    linarith
  · rw [indicator_of_notMem hy]; exact (p.G_pos le_rfl).le

lemma test_frame : Frame p.test := by
  refine ⟨memLp_top_of_bound (p.fill_meas p.zone_open p.wall_sector.meas).aestronglyMeasurable
    (1000*p.D*p.H) (.of_forall fun y => ?_), .of_forall fun _ => p.fill_nonneg ..,
    -Real.log (4*p.r), -Real.log (p.r/(8*p.D)), .of_forall fun y hy => ?_⟩
  · simpa only [test, Real.norm_of_nonneg (p.fill_nonneg _ _ _)] using p.test_le y
  · rw [test,fill] at hy
    have hx := mem_of_indicator_ne_zero hy
    exact Ico_subset_Icc_self ((mem_radialBand
      (div_pos p.r_pos (mul_pos (by norm_num) p.D_pos))
      (mul_pos (by norm_num) p.r_pos) y).mpr ⟨p.zone_radius_min hx,hx.2.1.2.le⟩)

lemma fuel_le {n : ℕ} (hn : 0 < n) : p.fuel n ≤ p.marker := by
  intro y
  rw [fuel, fill]
  by_cases hy : y ∈ lit (p.active n) p.drive
  swap
  · rw [indicator_of_notMem hy]; exact plate_nonneg ..
  have tiny : p.tiny < radius y :=
    (le_mul_of_one_le_left p.tiny_pos.le
      (by exact_mod_cast (show 1 ≤ n from hn))).trans_lt hy.2.1
  have hk := p.k_pos
  have lo : p.r / (10^6*(p.k:ℝ)) ≤ p.tiny :=
    div_le_div_of_nonneg_left p.r_pos.le (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) hk.le)
  have hz : y ∈ p.drive ×ˢ radialBand (p.r / (10^6*(p.k:ℝ))) (6*p.r) :=
    ⟨hy.1,(mem_radialBand (div_pos p.r_pos (by positivity))
      (mul_pos (by norm_num) p.r_pos) y).mpr
      ⟨lo.trans_lt tiny, le_trans hy.2.2.le (by linarith [p.r_pos])⟩⟩
  rw [indicator_of_mem hy, marker, plate, indicator_of_mem hz]
  refine le_trans (div_le_div_of_nonneg_left p.E_pos.le p.tiny_pos tiny.le)
    (le_max_of_le_left ?_)
  have hr := p.r_pos
  have hh := p.H_pos
  rw [E,Target.tiny]
  field_simp
  nlinarith [p.k_ge]

lemma fuel_frame {n : ℕ} (hn : 0 < n) : Frame (p.fuel n) :=
  p.marker_frame.of_le (p.fill_meas (p.active_open n) p.drive_sector.meas).aemeasurable
    (.of_forall fun _ => p.fill_nonneg ..) (.of_forall (p.fuel_le hn))

lemma target_le : p.target ≤ p.test := by
  intro y
  rw [target,plate]
  by_cases hy : y ∈ p.home ×ˢ radialBand p.r (2*p.r)
  swap
  · rw [indicator_of_notMem hy]; exact p.fill_nonneg ..
  obtain ⟨lo,hi⟩ := (mem_radialBand p.r_pos (mul_pos (by norm_num) p.r_pos) y).mp hy.2
  have hz : y ∈ lit p.zone p.wall := by
    refine ⟨p.home_sector.subset hy.1, ⟨radius_pos _, by linarith⟩,
      show p.r/4 < radius y * (p.x y.1 + 1/2) from ?_⟩
    nlinarith [(abs_le.mp (p.polar.home_coord _ hy.1)).1, p.r_pos]
  rw [indicator_of_mem hy, test, fill, indicator_of_mem hz, max_eq_left p.H_pos.le,
    le_div_iff₀ (radius_pos _), E, mul_comm _ p.H]
  exact mul_le_mul_of_nonneg_left hi p.H_pos.le

lemma left_eq (j) :
    p.left j = ((Prod.fst ⁻¹' p.tail j)ᶜ).indicator p.test := by
  ext y
  simp only [left,test,fill,lit,indicator,mem_sdiff,mem_compl_iff,mem_preimage]
  grind

lemma left_le (j) : p.left j ≤ p.test := by
  intro y
  rw [left_eq,indicator]; split
  · exact le_rfl
  exact p.fill_nonneg ..

/-! ## Product charges -/

private def gift (I : Set Xi) := I.indicator fun _ => p.E

private lemma budget (hi : IsOpen I) (hz : ∀ a, (a,(0:ℝ)) ∉ I) (s) :
    Budget s (p.fill I s) (p.gift I) := by
  refine ⟨hi.lowerSemicontinuousOn_indicator p.E_pos.le,
    fun _ _ _ _ => indicator_nonneg (fun _ _ => p.E_pos.le) _,
    fun a _ => indicator_of_notMem (hz a) _, .of_forall fun y hy => ?_⟩
  rw [gift]
  by_cases z : (y.1,radius y) ∈ I
  · rw [indicator_of_mem z, fill, indicator_of_mem (show y ∈ lit I s from ⟨hy,z⟩),
      mul_div_cancel₀ _ (radius_pos _).ne']
  · rw [indicator_of_notMem z]
    exact mul_nonneg (radius_pos _).le (p.fill_nonneg ..)

private lemma fuel_budget (n : ℕ) :
    Budget p.drive (p.fuel n) (p.gift (p.active n)) :=
  p.budget (p.active_open _) (fun _ hz =>
    (mul_nonneg (Nat.cast_nonneg _) p.tiny_pos.le).not_gt hz.1) _

private lemma zero_cost (s) : Budget s (0 : Image) (fun _ => 0) :=
  ⟨continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _,
    fun _ _ _ _ => le_rfl, fun _ _ => rfl, by simp⟩

private lemma charge {f g : Image} {s₁ s₂ : Cut}
    {e d : Xi → ℝ} (hs₁ : Sector p.i s₁) (hs₂ : Sector p.i s₂)
    (he : Budget s₁ f e) (hd : Budget s₂ g d)
    (pay : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s, ∀ r u : ℝ, 0 ≤ r → 0 ≤ u →
      (c,r+u) ∈ I → r*p.x a + u*p.x b = (r+u)*p.x c →
      e (a,r) = p.E ∨ d (b,u) = p.E) :
    MT.Charge s₁ s₂ f g (p.fill I s) := by
  refine ⟨_,hs₁,hs₂,_,_,he,hd,.of_forall fun y _ a ha b hb r u hr hu es ex => ?_⟩
  have le := he.nonneg a ha r hr
  have ld := hd.nonneg b hb u hu
  rw [fill]
  by_cases z : y ∈ lit I s
  · rw [indicator_of_mem z, mul_div_cancel₀ _ (radius_pos _).ne']
    specialize pay a ha b hb _ z.1 r u hr hu
    rw [es] at pay
    rcases pay z.2 (p.mix es ex) with h|h <;> linarith
  · rw [indicator_of_notMem z, mul_zero]
    exact add_nonneg le ld

lemma test_charge : MT.Charge p.wall p.drive p.test 0 p.test := by
  apply p.charge p.wall_sector p.drive_sector
    (p.budget p.zone_open (fun _ hz => lt_irrefl _ hz.1.1) _) (zero_cost _)
  intro a _ b hb c _ r u hr hu hz e
  have big : p.r/4 < r * (p.x a + 1/2) :=
    lt_of_lt_of_le hz.2 (by dsimp; linarith [mul_nonpos_of_nonneg_of_nonpos hu (p.drive_neg hb)])
  have pos : 0 < r := lt_of_le_of_ne hr (by rintro rfl; linarith [p.r_pos])
  left; exact indicator_of_mem (show (a,r) ∈ p.zone from
    ⟨⟨pos,(le_add_of_nonneg_right hu).trans_lt hz.1.2⟩,big⟩) _

lemma fuel_charge (n : ℕ) :
    MT.Charge p.drive p.drive (p.fuel n) (p.fuel 1) (p.fuel (n+1)) := by
  apply p.charge p.drive_sector p.drive_sector (p.fuel_budget _) (p.fuel_budget _)
  intro a _ b _ c _ r u hr hu hz _
  change (r+u) ∈ Ioo _ _ at hz
  obtain ⟨lo,hi⟩ := hz
  rw [Nat.cast_add, add_mul] at lo
  by_cases h : n * p.tiny < r
  · left; exact indicator_of_mem (show (a,r) ∈ p.active n from ⟨h,by linarith⟩) _
  · right; exact indicator_of_mem
      (show (b,u) ∈ p.active 1 from ⟨by dsimp; linarith,by linarith⟩) _

/-- Drive share pays for left target from any suffix term. -/
lemma left_charge {j l : ℕ} (hj : j < l) :
    MT.Charge p.drive (p.tail j) (p.fuel (l-j)) 0 (p.left l) := by
  apply p.charge p.drive_sector (p.tail_sector j) (p.fuel_budget _) (zero_cost _)
  intro a ha b hb c hc r u hr hu hz e
  have hc' : p.x c < p.line l := not_le.mp fun h => hc.2 ⟨hc.1,h⟩
  have ht : p.r / 4 < r+u :=
    hz.2.trans_le (mul_le_of_le_one_right hz.1.1.le (by dsimp; linarith [p.line_le l]))
  have h : (r+u)*(p.line j - p.line l) < 3*r := by
    have h₁ := mul_le_mul_of_nonneg_left (show p.line j - p.x a ≤ 3 by
      linarith [p.line_le j, p.drive_lower ha]) hr
    have h₂ := mul_le_mul_of_nonneg_left (show p.line j ≤ _ from hb.2) hu
    have h₃ := mul_lt_mul_of_pos_left hc' (show 0 < r+u from hz.1.1)
    linarith
  have e₁ : p.line j - p.line l = (↑(l-j) : ℝ) / (16*p.k : ℝ) := by
    rw [Nat.cast_sub hj.le, sub_div, line, line]
    ring
  rw [e₁] at h
  left
  suffices lo : (↑(l-j) : ℝ)*p.tiny < r from
    indicator_of_mem (show (a,r) ∈ p.active (l-j) from
      ⟨lo, (le_add_of_nonneg_right hu).trans_lt hz.1.2⟩) _
  have hk := p.k_pos
  have hh : (p.r / 4) * ((↑(l-j) : ℝ) / (16*p.k : ℝ)) < 3*r :=
    (mul_le_mul_of_nonneg_right ht.le (by positivity)).trans_lt h
  unfold tiny
  field_simp at hh ⊢
  linarith [mul_nonneg hr hk.le]

end Target
end OAI.NumberTheory.Langlands.WeightMonodromy.Arena

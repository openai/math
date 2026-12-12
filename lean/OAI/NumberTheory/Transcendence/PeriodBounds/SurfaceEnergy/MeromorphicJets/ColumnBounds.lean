module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphColumns
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CompactExtension

/-!
# Uniform bounds on graph columns, including at moved centers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line

variable [IsSurface S] {p : Port S} {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}

lemma polar_reg (hx : x ∈ p.tile.target) {y : S} (hy : y ∈ p.tile.target) (hn : y ≠ x)
    {e : S → ℂ} (h : L.Regular e y) (l : ℕ) :
    L.Regular (polarMono (coord p) e x l) y := by
  have ha := (coordCoord hy).1.sub (hol_const (a := coord p x))
  have hz : coord p y - coord p x ≠ 0 :=
    sub_ne_zero.mpr (fun he => hn ((deck p).symm.injOn hy hx he))
  refine (h.mul ((ha.pow (l+1)).inv₀ (pow_ne_zero _ hz))).congr ?_
  exact Eventually.of_forall fun z => by simp [polarMono,div_eq_mul_inv,mul_comm]

omit [IsSurface S] in
lemma mem_add_disk {b : ℝ} (hp : (p.add b).sound) (hx : x ∈ p.tile.target) :
    x ∈ (p.add b).disk ↔ ‖coord p x‖ ≤ Real.exp b := by
  rw [mem_disk_coord hp hx, coord_add, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos b).le, div_le_one (Real.exp_pos b)]

def Seed.column (s : Seed S ι) (P : ι → Port S) (j : ι) (δ : ℂ) (l : ℕ) : S → ℂ :=
  s.line.spout (coord (P j)) (place (P j) δ) (s.portFrame j) l

omit [IsSurface S] in
lemma Seed.col_zero (s : Seed S ι) (P : ι → Port S) (j : ι) (l : ℕ) :
    s.column P j 0 l = s.sectionFn P j l := by
  rw [column, place_zero]; rfl

omit [IsSurface S] in
lemma Sound.puff_down {b c : ℝ} (H : Sound s (puff P b)) (h : c ≤ b) :
    Sound s (puff P c) :=
  ⟨H.legal.puff_mono h, H.good.acyclic, fun i x hx =>
    H.good.frame i x ((P i).disk_mono h hx)⟩

variable [CompactSpace S]

def Thin (L : Line S) (f : S → ℂ) (x : S) (C : ℝ) : Prop :=
  L.Regular f x ∧ L.ink.size f x ≤ C

structure Shade (s : Seed S ι) (P : ι → Port S) where
  b : ℝ
  η : ℝ
  C : ℝ
  pos : 0 < b
  tiny : η ∈ Ioc (0 : ℝ) 1
  cp : 0 < C
  H : Sound s (puff P b)
  size (i : ι) : ∀ x ∈ (puff P b i).disk,
    s.line.ink.size (s.portFrame i) x ≤ C ∧ (s.line.ink.size (s.portFrame i) x)⁻¹ ≤ C
  shield (j : ι) (δ : ℂ) (hδ : ‖δ‖ ≤ η) (l : ℕ) :
    (∀ x ∈ (puff P b j).disk, Thin s.line
      (s.column P j δ l - polarMono (coord (P j)) (s.portFrame j) (place (P j) δ) l) x C) ∧
    ∀ x ∉ (puff P b j).disk, Thin s.line (s.column P j δ l) x C

lemma polar_size (e h : S → ℂ) (l : ℕ) (x y : S) :
    L.ink.size (polarMono h e x l) y =
      L.ink.size e y / ‖h y - h x‖^(l+1) := by
  simp [Weight.size,polarMono]
  ring

lemma Sound.shade [Finite ι] (H : Sound s P) : Nonempty (Shade s P) := by
  obtain ⟨r,hr,HR⟩ := H.margin
  obtain ⟨b,hb,hbr⟩ := exists_between hr
  let k := puff P b
  let u := puff P r
  have Hb : Sound s k := HR.puff_down hbr.le
  choose D hD gd using fun i => H.good.acyclic.clear.graft
    (Hb.legal.sound i).closed (HR.legal.sound i).core_open ((P i).disk_subset_core hbr)
  choose F hF hf using fun i => bound_frame (HR.legal.sound i).compact (HR.good.frame i)
  choose B hB hi using fun i => bound_inv (Hb.legal.sound i).compact (Hb.good.frame i)
  obtain ⟨C,hC,hc⟩ : ∃ C > 0, ∀ i, max (max (F i) (B i)) (D i * F i) ≤ C := by
    exact ((eventually_gt_atTop _).and (eventually_all.mpr fun _ => eventually_ge_atTop _)).exists
  simp only [max_le_iff] at hc
  refine ⟨⟨b, min 1 (Real.exp b - 1), C, hb,
    ⟨lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)),min_le_left ..⟩,
    hC, Hb, fun i y hy => ⟨(hf i y ((P i).disk_mono hbr.le hy)).trans (hc i).1.1,
      (hi i y hy).trans (hc i).1.2⟩, fun j δ hδ l => ?_⟩⟩
  let x := place (P j) δ
  rw [le_min_iff] at hδ
  have hx : x ∈ (k j).disk := (P j).disk_subset_add hb.le (placeUnit _ hδ.1)
  have xt : x ∈ (P j).tile.target := (Hb.legal.sound j).disk_target hx
  let q := polarMono (coord (P j)) (s.portFrame j) x l
  have hq (y : S) (hy : y ∈ (u j).disk) (hn : y ≠ x) : s.line.Regular q y :=
    polar_reg xt ((HR.legal.sound j).disk_target hy) hn (HR.good.frame j y hy).1 l
  obtain ⟨f,h₁,h₂⟩ := gd j _ (hF j).le q (by
    rintro y ⟨hy,hn⟩
    have hy' := (u j).core_subset_disk hy
    refine ⟨hq y hy' (ne_of_mem_of_not_mem hx hn).symm, ?_⟩
    unfold q
    rw [polar_size, coord_place (unitDeck (H.legal.sound j) hδ.1)]
    refine (div_le_self (Weight.nonneg ..) (one_le_pow₀ ?_)).trans (hf j y hy')
    have ht := lt_of_not_ge (mt (mem_add_disk (Hb.legal.sound j)
      ((HR.legal.sound j).disk_target hy')).mpr hn)
    exact (show 1 ≤ ‖coord (P j) y‖ - ‖δ‖ by linarith [hδ.2]).trans (norm_sub_norm_le ..))
  have sol : s.line.Solves x q f := by
    refine ⟨(h₁ x hx).1, fun y hn => ?_⟩
    by_cases hy : y ∈ (k j).disk
    · simpa using (h₁ y hy).1.add (hq y ((P j).disk_mono hbr.le hy) hn)
    exact (h₂ y hy).1

  rw [show s.column P j δ l = f from sol.part H.good.acyclic.h0]
  exact ⟨fun y hy => ⟨(h₁ y hy).1,(h₁ y hy).2.trans (hc j).2⟩,
    fun y hy => ⟨(h₂ y hy).1,(h₂ y hy).2.trans (hc j).2⟩⟩

namespace Shade

variable (D : Shade s P)

abbrev R : ℝ := Real.exp D.b

lemma one_lt : 1 < D.R := Real.one_lt_exp_iff.mpr D.pos

include D
lemma base : Sound s P := D.H.base D.pos.le

lemma source (i : ι) (hz : ‖z‖ ≤ D.R) : z ∈ (deck (P i)).source :=
  diskDeck (D.H.legal.sound i) hz

lemma frame (i : ι) (hz : ‖z‖ ≤ D.R) :
    s.line.Frame (s.portFrame i) (place (P i) z) :=
  D.H.good.frame i _ (placeDisk _ hz)

lemma read (i : ι) (hz : ‖z‖ ≤ D.R) (h : Thin s.line f (place (P i) z) D.C) :
    AnalyticAt ℂ ((f / s.portFrame i) ∘ place (P i)) z ∧
      ‖(f / s.portFrame i) (place (P i) z)‖ ≤ D.C * D.C :=
  ⟨((D.frame i hz).read _ (D.source i hz)).mp h.1,
   s.line.ink.ratio_le (D.frame i hz).2 (D.size i _ (placeDisk _ hz)).2 h.2⟩

lemma inner (j : ι) (l : ℕ) (hx : x ∈ (puff P D.b j).disk) :
    Thin s.line (s.sectionFn P j l - s.polar P j l) x D.C := by
  have := (D.shield j 0 (by simpa using D.tiny.1.le) l).1 x hx
  rw [s.col_zero, place_zero] at this
  exact this

lemma outer (j : ι) (l : ℕ) (hx : x ∉ (puff P D.b j).disk) :
    Thin s.line (s.sectionFn P j l) x D.C := by
  rw [← s.col_zero]
  exact (D.shield j 0 (by simpa using D.tiny.1.le) l).2 x hx

lemma tail (i j : ι) (l : ℕ) (hz : ‖z‖ ≤ D.R) :
    AnalyticAt ℂ (s.tail P i j l) z ∧ ‖s.tail P i j l z‖ ≤ D.C * D.C := by
  refine D.read _ hz (f := s.sectionFn P j l - s.tip P i j l) ?_
  have hx := placeDisk (P i) hz
  unfold Seed.tip
  split
  · subst j; exact D.inner i l hx
  · rw [sub_zero]
    exact D.outer j l (disjoint_left.mp (D.H.legal.disjoint ‹_›) hx)

lemma tail_an (i j : ι) (l : ℕ) :
    AnalyticOnNhd ℂ (s.tail P i j l) (closedBall 0 D.R) :=
  fun _ hz => (D.tail i j l (by simpa using hz)).1

lemma G_bound (i j : ι) (m l : ℕ) :
    ‖s.G P i j m l‖ ≤ D.C * D.C / D.R ^ m :=
  norm_coeff_taylorSeries_le (Real.exp_pos _)
    ((D.tail_an i j l).differentiableOn.diffContOnCl_ball (Subset.refl _))
    (fun z hz => (D.tail i j l (by simpa using sphere_subset_closedBall hz)).2) _

lemma hasSum (i j : ι) (l : ℕ) (hz : ‖z‖ < D.R) :
    HasSum (fun k => s.G P i j k l * z^k) (s.tail P i j l z) := by
  simpa [Seed.G] using hasSum_taylorSeries
    ((D.tail_an i j l).differentiableOn.mono ball_subset_closedBall)
    (z := z) (by simpa)

end Shade

lemma Sound.decay [Finite ι] (H : Sound s P) :
    ∃ a > 0, ∃ C > 0, ∀ i j m l,
      ‖s.G P i j m l‖ ≤ C * Real.exp (-a * ((m : ℝ) + l + 1)) := by
  obtain ⟨a,ha,Ha⟩ := H.margin
  obtain ⟨D⟩ := Ha.shade
  have hc := mul_pos D.cp D.cp
  refine ⟨a,ha,_,hc,fun i j m l => ?_⟩
  rw [show -a * ((m : ℝ) + l + 1) = -(a*m + a*(l+1)) by ring,
    Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have hscale := congrArg (‖·‖) (H.scale (fun _ => a) i j m l)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hscale
  rw [← hscale]
  exact (D.G_bound i j m l).trans (div_le_self hc.le (one_le_pow₀ D.one_lt.le))

omit [CompactSpace S] in
lemma polar_port (hp : p.sound) {e : S → ℂ} (hz : z ∈ (deck p).source)
    (he : e (place p z) ≠ 0) (l : ℕ) :
    polarMono (coord p) e p.center l (place p z) / e (place p z) = 1 / z^(l+1) := by
  rw [polarMono, coord_center hp, coord_place hz, sub_zero, div_right_comm, div_self he]

lemma Shade.tail_eq [DecidableEq ι] (D : Shade s P)
    (i j : ι) (l : ℕ) (hz : ‖z‖ ≤ D.R) :
    s.tail P i j l z =
      s.sectionFn P j l (place (P i) z) / s.portFrame i (place (P i) z)
      - (if i = j then 1 / z^(l+1) else 0) := by
  simp only [Seed.tail, Function.comp_apply, Pi.div_apply, Pi.sub_apply, sub_div]
  congr 1
  obtain rfl|hne := eq_or_ne i j
  · simpa using! polar_port (D.base.legal.sound i) (D.source i hz) (D.frame i hz).2 l
  simp [hne]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

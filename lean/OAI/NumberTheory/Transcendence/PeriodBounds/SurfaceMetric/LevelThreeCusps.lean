module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspKernels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteArea
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ModularCores
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspParameter
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspPlots
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.Modular

/-!
# Cusp coordinates on the modular curve and covers

We transfer from OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve.Disks. Representatives modulo
the kernel and signed translations are intrinsic: their chart tips agree
just if the height-1 tails meet, just if representatives are equivalent.
Thus we can index cusps by the actual points outside the open.

We count widths by partitioning cosets according to tips; each part is
a disjoint union of two orbits under translation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

namespace DoubleLeakage

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve UpperHalfPlane ModularGroup CongruenceSubgroup
open Function.Periodic Set Filter Topology
open scoped MatrixGroups

local notation "G" => SL(2, ℤ)

variable {R : LevelThreeModel} (r : Roof R.p)

local notation "W" => width (anchor R r)

lemma neat : IsNeat (anchor R r) := .gamma le_rfl (sub R r)

/-! ## Charts -/

structure CuspCoordinates where
  c : G → Tile r.cap.X
  src (g : G) : (c g).source = Metric.ball 0 (cuspRadius (W g) 1)
  param (g : G) (z : ℍ) : c g (qParam (W g) z) = r.cap.ι (r.q (g • z))
  tends (g : G) : Heads r g (c g 0)
  onto : range (fun g => c g 0) = (range r.cap.ι)ᶜ

lemma pen [Hull] [Hoist] : Nonempty (CuspCoordinates r) := by
  let := Analytic.Plots.ofManifold ℂ r.cap.X
  have ok := Analytic.Plots.atlasOK ℂ r.cap.X
  have dim : Analytic.PureDim r.cap.X 1 := by simpa using ok.pureDim
  let u := r.cap.ι ∘ r.q
  have fib : Fibers (anchor R r) u := fun z w =>
    r.cap.embed.injective.eq_iff.trans (fiber R r z w)
  have e : range u = range r.cap.ι := r.q_reg.surj.range_comp r.cap.ι
  have h : MCurve.Uniform (anchor R r) u := ⟨neat r, dim,
    fun z => fib.chart (neat r) z
      ((CuspPlotTheory.half.holAt_iff ok).mpr (r.cap.hol.comp r.q_hol z)) (dim _),
    fib, by rw [e]; exact r.cap.finite.subset (fun _ hz => hz.2)⟩
  have dense : DenseRange u := show Dense (range u) from e.symm ▸ r.cap.dense
  let c (g : G) : Tile r.cap.X := Tile.ofInjOn (h.disk g)
    (Metric.ball 0 (cuspRadius (W g) 1)) Metric.isOpen_ball
    ((h.disk_inj g).mono fun z hz => (eq_or_ne z 0).imp_right fun ne =>
      q_surj_ball (width_pos _ g) zero_le_one hz ne)
    (by
      intro z hz
      apply (CuspPlotTheory.plane.holAt_iff ok).mp
      rcases eq_or_ne z 0 with rfl | ne
      · exact (h.chart_disk g).regAt
      -- As Disks, chart_disk
      obtain ⟨τ,_,rfl⟩ := q_surj_ball (width_pos _ g) zero_le_one hz ne
      have : NeZero (W g) := ⟨(width_pos _ g).ne'⟩
      apply (chart_q (n := W g) τ).regAt_comp_iff.mp
      rw [show h.disk g ∘ q (W g) = _ from funext (h.disk_q g)]
      exact ((h.chart _).comp (chart_smul_SL g τ)).regAt)
  exact ⟨⟨c,fun _ => rfl,h.disk_q,h.tendsto_disk_zero,by rw [← e]; exact (h.cusps' dense).symm⟩⟩

/-! ## Comparing tips -/

def SameCuspClass (g b : G) : Prop :=
  ∃ d ∈ anchor R r, ∃ n : ℤ, g = d * b * T ^ n ∨ g = -(d * b * T ^ n)

variable {r} {g b : G} {z w : ℍ}

-- For SL₂(ℤ), action equality entails equality up to sign.
lemma pm (h : ∀ z : ℍ, g • z = b • z) : g = b ∨ g = -b := by
  let x : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  have hx : x ∈ fdo := by norm_num [x, fdo, Complex.normSq_apply]
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo (g := b⁻¹ * g) hx
    (by rwa [mul_smul, h, inv_smul_smul]) with e|e
  · exact .inl (inv_mul_eq_one.mp e).symm
  · right
    rw [inv_mul_eq_iff_eq_mul] at e
    simpa using e

lemma meet [Hull] [Hoist] (hz : 1 < z.im) (hw : 1 < w.im)
    (eq : r.q (g • z) = r.q (b • w)) : SameCuspClass r g b := by
  obtain ⟨d,m,e⟩ := (fiber R r ..).mp eq
  let t := b⁻¹ * d * g
  have et : t • z = w := by
    rw [mul_smul, mul_smul, e, inv_smul_smul]
  -- As MCurve.Disks translate_high. Also OAI.NumberTheory.Transcendence.PeriodRelations.ModCocycle.triangular.
  have zero : t 1 0 = 0 := by
    by_contra n
    exact hw.not_ge (et ▸ (im_le_inv z t n).trans (div_le_one_of_le₀ hz.le z.im_pos.le))
  obtain ⟨n,a⟩ := exists_eq_T_zpow_of_c_eq_zero zero
  refine ⟨d⁻¹,(anchor R r).inv_mem m,n,pm fun x => ?_⟩
  rw [mul_smul, ← a, ← mul_smul, show d⁻¹ * b * t = g by dsimp only [t]; group]

def wake (r : Roof R.p) (g : G) (H : ℝ) : Set r.T :=
  (fun z : ℍ => r.q (g • z)) '' {z | H < z.im}

lemma SameCuspClass.shift [Hull] [Hoist] (h : SameCuspClass r g b) :
    ∃ n : ℤ, (∀ z : ℍ, r.q (g • z) = r.q (b • (T ^ n • z))) ∧
      ∀ H, wake r g H = wake r b H := by
  obtain ⟨d,m,n,h⟩ := h
  have e (z : ℍ) : r.q (g • z) = r.q (b • (T ^ n • z)) := by
    refine ((fiber R r ..).mpr ⟨d,m,?_⟩).symm
    rw [← mul_smul, ← mul_smul]
    rcases h with rfl|rfl
    · rfl
    · rw [SL_neg_smul]
  refine ⟨n,e,fun H => ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,show H < _ by rw [im_T_zpow_smul]; exact hz,(e z).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨T ^ (-n) • z, show H < _ by rw [im_T_zpow_smul]; exact hz, (e _).trans
      (by rw [zpow_neg, smul_inv_smul])⟩

lemma heads_unique {x y : r.cap.X} (a : Heads r g x) (b : Heads r g y) : x = y :=
  tendsto_nhds_unique (l := atImInfty) a b

namespace CuspCoordinates

variable (p : CuspCoordinates r)
def tip (g : G) := p.c g 0

lemma outside (b : G) : p.tip b ∉ range r.cap.ι := p.onto.le ⟨_,rfl⟩

lemma in_tip (b : G) : p.tip b ∈ (p.c b).target :=
  (p.c b).map_source (by rw [p.src]; exact Metric.mem_ball_self (cuspRadius_pos ..))

lemma target (x : r.T) (b : G) : r.cap.ι x ∈ (p.c b).target ↔ x ∈ wake r b 1 := by
  rw [← (p.c b).image_source_eq_target, p.src]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨τ,hτ,rfl⟩ := q_surj_ball (width_pos _ b) zero_le_one hz
      (by rintro rfl; exact p.outside b ⟨_,e.symm⟩)
    rw [p.param] at e
    exact ⟨_,hτ,r.cap.embed.injective e⟩
  · rintro ⟨τ,hτ,rfl⟩
    exact ⟨_, (q_ball_iff (width_pos _ b) ..).mpr hτ, p.param ..⟩

variable [Hull] [Hoist]

-- Idea compares Modularity.LLC.C.Cusps.of_cusp_eq_int.
lemma hit (hx : ((p.c g).target ∩ (p.c b).target).Nonempty) : SameCuspClass r g b := by
  obtain ⟨_,⟨h₁,h₂⟩,x,rfl⟩ := r.cap.dense.inter_open_nonempty _
    ((p.c g).open_target.inter (p.c b).open_target) hx
  obtain ⟨z,hz,rfl⟩ := (p.target ..).mp h₁
  obtain ⟨w,hw,e⟩ := (p.target ..).mp h₂
  exact meet hz hw e.symm

lemma tip_eq : p.tip g = p.tip b ↔ SameCuspClass r g b := by
  constructor
  · exact fun h => p.hit ⟨_,p.in_tip g,h.symm ▸ p.in_tip b⟩
  intro h
  obtain ⟨n,e,-⟩ := h.shift
  have t : Tendsto (T ^ n • ·) atImInfty atImInfty := by
    refine tendsto_smul_atImInfty (g := (((T ^ n : G) : SL(2, ℝ)) : GL (Fin 2) ℝ)) ?_
    change (((T ^ n : G) 1 0 : ℤ) : ℝ) = 0
    rw [coe_T_zpow]; simp
  apply heads_unique (p.tends g)
  exact ((p.tends b).comp t).congr fun z => congrArg r.cap.ι (e z).symm

end CuspCoordinates

/-! ## Counting widths -/

open MulAction Function

def key (r : Roof R.p) (g : G) : G ⧸ anchor R r := (g⁻¹ : G)

lemma all_keys (r : Roof R.p) : Surjective (key r) :=
  QuotientGroup.mk_surjective.comp inv_surjective

def track (r : Roof R.p) (b : G) := orbit (Subgroup.zpowers T) (key r b)

lemma turn (r : Roof R.p) (a g b : G) :
    a • key r b = key r g ↔ g * a * b⁻¹ ∈ anchor R r := by
  change ((a * b⁻¹ : G) : G ⧸ anchor R r) = ((g⁻¹ : G) : G ⧸ anchor R r) ↔ _
  rw [eq_comm, QuotientGroup.eq, inv_inv, mul_assoc]

lemma nat_eq {a b : ℕ} (h : ∀ n : ℤ, (a : ℤ) ∣ n ↔ (b : ℤ) ∣ n) : a = b :=
  Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ((h _).mpr dvd_rfl))
    (Int.natCast_dvd_natCast.mp ((h _).mp dvd_rfl))

lemma track_card (b : G) : (track r b).ncard = W b := by
  rw [track, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (orbitZPowersEquiv T (key r b))).trans ?_
  rw [Nat.card_zmod]
  apply nat_eq
  intro n
  rw [← zpow_smul_eq_iff_minimalPeriod_dvd, turn, width_dvd_iff]

lemma in_track :
    key r g ∈ track r b ↔ ∃ d ∈ anchor R r, ∃ n : ℤ, g = d * b * T ^ n := by
  rw [track, mem_orbit_iff]
  constructor
  · rintro ⟨⟨_,n,rfl⟩,e⟩
    exact ⟨_, (turn r (T ^ n) _ _).mp e, -n, by group⟩
  · rintro ⟨d,m,n,rfl⟩
    refine ⟨⟨_, -n, rfl⟩,(turn r (T ^ (-n)) _ _).mpr ?_⟩
    rwa [show d * b * T ^ n * T ^ (-n) * b⁻¹ = d by group]

lemma width_neg (b : G) : W (-b) = W b := by
  apply nat_eq
  intro n
  rw [width_dvd_iff, width_dvd_iff, neg_mul, inv_neg, neg_mul_neg]

def sector (r : Roof R.p) (b : G) := track r b ∪ track r (-b)

lemma in_sector : key r g ∈ sector r b ↔ SameCuspClass r g b := by
  simp only [sector, mem_union, in_track, mul_neg, neg_mul, SameCuspClass, exists_or,
    and_or_left]

lemma sector_card (b : G) : (sector r b).ncard = 2 * W b := by
  have sep : Disjoint (track r b) (track r (-b)) := by
    refine (orbit.eq_or_disjoint ..).resolve_left fun e => ?_
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := mem_orbit_iff.mp (orbit_eq_iff.mp e.symm)
    have h := (turn r (T ^ n) (-b) b).mp hn
    have v := (Gamma_normal 3).conj_mem _ (sub R r h) b⁻¹
    rw [neg_mul, neg_mul, mul_neg, neg_mul, inv_inv,
      show b⁻¹ * (b * T ^ n * b⁻¹) * b = T ^ n by group] at v
    have a := (Gamma_mem.mp v).1
    rw [Matrix.SpecialLinearGroup.coe_neg, coe_T_zpow] at a
    simp at a
    exact (by decide : (-1 : ZMod 3) ≠ 1) a
  rw [sector, ncard_union_eq sep, track_card, track_card, width_neg, two_mul]

variable [Hull] [Hoist] (p : CuspCoordinates r)

lemma width_eq (h : p.tip g = p.tip b) : W g = W b := by
  have e : sector r g = sector r b := by
    ext x
    obtain ⟨a,rfl⟩ := all_keys r x
    rw [in_sector, in_sector, ← p.tip_eq, ← p.tip_eq, h]
  have v := congrArg Set.ncard e
  rw [sector_card, sector_card] at v
  omega

/-! ## From representatives to LevelThreeCuspData -/

structure Bearing {I : Type} (β : I → G) : Prop where
  inj : Injective (p.tip ∘ β)
  tips : range (p.tip ∘ β) = (range r.cap.ι)ᶜ

namespace Bearing

variable {p} {I : Type} {β : I → G} (d : Bearing p β)
include d

lemma mate (g : G) : ∃! i, SameCuspClass r g (β i) := by
  obtain ⟨i,h⟩ := d.tips.ge (p.outside g)
  exact ⟨i,p.tip_eq.mp h.symm,fun j m => d.inj ((p.tip_eq.mpr m).symm.trans h.symm)⟩

lemma widths [Fintype I] : 2 * ∑ i, W (β i) = Γ(3).index * Nat.card (deck r.b) := by
  have all : ⋃ i, sector r (β i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨g,rfl⟩ := all_keys r x
    obtain ⟨i,m⟩ := (d.mate g).exists
    exact mem_iUnion.mpr ⟨i,in_sector.mpr m⟩
  have disj : Pairwise (Disjoint on fun i => sector r (β i)) := by
    refine fun i j ne => disjoint_left.mpr fun x h h' => ne ?_
    obtain ⟨g,rfl⟩ := all_keys r x
    exact (d.mate g).unique (in_sector.mp h) (in_sector.mp h')
  rw [← count, Subgroup.index_eq_card, ← ncard_univ, ← all,
    ncard_iUnion_of_finite (fun _ => toFinite _) disj, finsum_eq_sum_of_fintype]
  simp_rw [sector_card, Finset.mul_sum]

lemma tails (H : ℝ) (τ : ℍ) :
    ¬ inCore H τ ↔ ∃ i, ∃ z : ℍ, H < z.im ∧ r.q τ = r.q (β i • z) := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := not_forall.mp h
    obtain ⟨i,m⟩ := (d.mate g⁻¹).exists
    obtain ⟨n,e,-⟩ := m.shift
    exact ⟨i, T ^ n • (g • τ), by rw [im_T_zpow_smul]; exact not_le.mp hg,
      by rw [← e, inv_smul_smul]⟩
  · rintro ⟨i,z,hz,e⟩ h
    rw [core_q _ _ e, core_smul] at h
    exact hz.not_ge (by simpa only [one_smul] using h 1)

def spires [Fintype I] : LevelThreeCuspData R r where
  I := I
  β := β
  w i := W (β i)
  pos i := width_pos ..
  c := p.c ∘ β
  source i := p.src _
  param i z _ := p.param _ _
  centers := d.tips
  disjoint _ _ ne :=
    disjoint_left.mpr fun x h h' => ne (d.inj (p.tip_eq.mpr (p.hit ⟨x,h,h'⟩)))
  dvd {N} h i := by
    have sub' : anchor R r ≤ Γ(N) := by rintro _ ⟨a,m,rfl⟩; exact h a m
    rw [← width_Gamma N (β i), ← Int.natCast_dvd_natCast, width_dvd_iff]
    exact sub' ((width_dvd_iff ..).mp dvd_rfl)
  complete τ h := by
    obtain ⟨i,z,hz,e⟩ := (d.tails ..).mp h
    exact ⟨i,(p.target _ _).mpr ⟨z,hz,e.symm⟩⟩
  bound := by rw [← d.widths]; omega
  reps g := by
    refine (existsUnique_congr (fun i => ?_)).mp (d.mate g)
    change (∃ a ∈ Γ(3).subtype '' ↑(R.kernel r), _) ↔ _
    rw [exists_mem_image]
    rfl
  width i n := width_dvd_iff ..
  tails := d.tails
  widths := d.widths

end Bearing

lemma has_spires (R : LevelThreeModel) (r : Roof R.p) : Nonempty (LevelThreeCuspData R r) := by
  obtain ⟨p⟩ := pen r
  let := r.cap.finite.fintype
  choose β e using show ∀ x : ↥((range r.cap.ι)ᶜ : Set r.cap.X), ∃ g, p.tip g = x.val from
    fun x => p.onto.ge x.property
  have d : Bearing p β := by
    constructor <;> rw [show p.tip ∘ β = Subtype.val from funext e]
    · exact Subtype.val_injective
    · exact Subtype.range_val
  exact ⟨d.spires⟩

/-! ## View -/

variable (s : LevelThreeCuspData R r)

omit [Hull] [Hoist] in
lemma tips : BijOn s.tip univ (range r.cap.ι)ᶜ := by
  rw [← (image_univ (f := s.tip)).trans s.centers]
  refine (injOn_univ.mpr fun i j e => ?_).bijOn_image
  have h k : s.tip k ∈ (s.c k).target := (s.c k).map_source (s.zero_source k)
  exact of_not_not fun ne => disjoint_left.mp (s.disjoint ne) (h i) (e ▸ h j)

omit [Hull] [Hoist] in
lemma heads (i : s.I) : Heads r (s.β i) (s.tip i) := by
  have : NeZero (s.w i) := ⟨(s.pos i).ne'⟩
  change Tendsto _ atImInfty (𝓝 ((s.c i) 0))
  have high : ∀ᶠ z in atImInfty, 1 < z.im := tendsto_comap.eventually (eventually_gt_atTop 1)
  exact (((s.c i).continuousAt (s.zero_source i)).tendsto.comp
    ((tendsto_q (s.w i)).mono_right nhdsWithin_le_nhds)).congr'
      (high.mono fun z hz => s.param i z hz)

omit [Hull] [Hoist] in
lemma aligns (i : s.I) : p.tip (s.β i) = s.tip i := heads_unique (p.tends _) (heads s i)

omit [Hull] [Hoist] in
lemma bearing : Bearing p s.β := by
  have e : p.tip ∘ s.β = s.tip := funext (aligns p s)
  exact ⟨e.symm ▸ injOn_univ.mp (tips s).injOn, by rw [e]; exact s.centers⟩

lemma apart : p.tip S ≠ p.tip 1 := by
  intro h
  obtain ⟨d,m,n,e⟩ := p.tip_eq.mp h
  have v := (Gamma_mem.mp (sub R r m)).2.2.1
  have y : ((d * 1 * T ^ n) 1 0 : ZMod 3) = 0 := by
    rw [mul_one, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow]
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using v
  have ne : (S 1 0 : ZMod 3) ≠ 0 := by simp [coe_S]
  apply ne
  rcases e with e|e
  · rwa [e]
  · rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg,y,neg_zero]

include p in
lemma cutoff (H : ℝ) :
    Pairwise (fun i j => Disjoint (s.tail i H) (s.tail j H)) ↔ 1 ≤ H := by
  constructor
  · intro d
    by_contra! h
    obtain ⟨i,mi⟩ := ((bearing p s).mate S).exists
    obtain ⟨j,mj⟩ := ((bearing p s).mate 1).exists
    have diff : i ≠ j := by
      rintro rfl
      exact apart p ((p.tip_eq.mpr mi).trans (p.tip_eq.mpr mj).symm)
    have sep : Disjoint (wake r S H) (wake r 1 H) := by
      obtain ⟨_,_,ei⟩ := mi.shift
      obtain ⟨_,_,ej⟩ := mj.shift
      rw [ei,ej]
      exact d diff
    have high : H < I.im := by simpa using h
    have fix : S • I = I := stabilizer_I.mpr (by simp)
    exact disjoint_left.mp sep ⟨I,high,rfl⟩ ⟨I,high,by dsimp only; rw [one_smul,fix]⟩
  · intro h i j ne
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact ne ((bearing p s).inj (p.tip_eq.mpr (meet (h.trans_lt hz) (h.trans_lt hw) e.symm)))

lemma view : CuspCoverage s := by
  obtain ⟨p⟩ := pen r
  have eq (i) (g) : Heads r g (s.tip i) ↔ SameCuspClass r g (s.β i) := by
    rw [← p.tip_eq, aligns]
    exact ⟨heads_unique (p.tends _), fun h => h ▸ p.tends _⟩
  refine ⟨tips s, heads s, fun g => (existsUnique_congr (eq · g)).mpr ((bearing p s).mate g),
    fun i g h => ((eq i g).mp h).shift, ?_, cutoff p s, ?_, ?_⟩
  · intro β h
    have e : p.tip ∘ β = p.tip ∘ s.β :=
      funext fun i => p.tip_eq.mpr ((eq i _).mp (h i))
    have d : Bearing p β := ⟨e.symm ▸ (bearing p s).inj, e.symm ▸ (bearing p s).tips⟩
    refine ⟨d.spires, Equiv.refl _, fun i => ⟨rfl, (congrFun e i).trans (aligns p s i),
      (width_eq p (congrFun e i)).trans (nat_eq fun n => ?_)⟩⟩
    rw [width_dvd_iff, s.width]
    rfl
  · intro i z w hz hw
    have : NeZero (s.w i) := ⟨(s.pos i).ne'⟩
    rw [← r.cap.embed.injective.eq_iff, ← s.param i z hz, ← s.param i w hw,
      (s.c i).injOn.eq_iff (s.q_source i hz) (s.q_source i hw), param_eq]
  · rw [div_eq_div_iff (by exact_mod_cast Nat.card_pos.ne') (by norm_num),
      mul_comm _ 2]
    exact_mod_cast s.widths

end DoubleLeakage

public theorem Triad.of_prerequisites [Keel] [CuspAreaBounds] [Hull] [Hoist] : Triad where
  reef := Ballast.reef
  core_mono := DoubleLeakage.core_mono
  core_smul := DoubleLeakage.core_smul
  core_high := DoubleLeakage.core_high
  core_exhaust := DoubleLeakage.core_exhaust
  core_reduce := DoubleLeakage.core_reduce
  deep R := DoubleLeakage.deep R
  kernel_iff R r := DoubleLeakage.kernel_iff R r
  core_q := DoubleLeakage.core_q
  spires := DoubleLeakage.has_spires
  core_lift := DoubleLeakage.core_lift

public theorem CuspKernelLaws.of_prerequisites [Triad] [Hull] [Hoist] : CuspKernelLaws where
  triad := inferInstance
  qReach := SurfaceMetric.qReach
  ground R := DoubleLeakage.ground R
  base R := DoubleLeakage.base R
  extent := DoubleLeakage.extent
  exactKernel R := DoubleLeakage.exactKernel R
  intersection R := DoubleLeakage.intersection R
  view := DoubleLeakage.view

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

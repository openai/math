module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopWire
import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
import OAI.NumberTheory.Transcendence.Curves.Continuation.Tracing
import OAI.NumberTheory.Transcendence.Shared.PowerGrade
import OAI.NumberTheory.Transcendence.Shared.GenericPoint

/-!
# Wire estimates

We build the gate for a single edge and compose. Rank errors are allowed
a fixed (arbitrarily small) fraction of the ports, with only constant-factor
loss on composition. The δ parameter of analytic continuation can be
fixed before choosing the chain.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Curves Continuation Kernel MatrixApprox Filter Arith
open scoped Classical Kronecker PowerGrade
open Real (exp log)

variable {p : ℕ} [Fact p.Prime] {G : Ground p}
  {J : Type} [DecidableEq J] [Fintype J]
  {L : Levels} {s d : ℕ} {x y : G.V}
  (T : Track G J) (R : Race G J L s)

/-!
### Step clip

Number of jets to use `m=L.depth s d`; basic port multiplicity `jets`.
-/

private abbrev Levels.depth (L : Levels) (s d : ℕ) := s ^ (L.b+d)

private lemma depth_pos (hs : 0 < s) : 0 < L.depth s d := pow_pos hs _

private lemma depth_ge (hs : 0 < s) : L.jets s ≤ L.depth s d :=
  Nat.pow_le_pow_right hs (by omega)

private abbrev Race.Coil (R : Race G J L s) (d : ℕ) (x y : G.V) :=
  Cover.StepMat R.A G.emb (G.pt x) (G.pt y) (L.depth s d)

/-- Scalar sheet step clipped to our budgets. -/
private structure OnBudget (C ε : ℝ) (S : R.Coil d x y) : Prop where
  good : ∃ r ≤ (R.A.deg * ((ε/2) * L.jets s) : ℝ),
    ∃ H ≤ (ε/7) * L.cost s d, Cover.GoodStep S R.A.deg r H C

variable {C ε : ℝ}

private lemma exists_step (J : Type) [DecidableEq J] [Fintype J]
    [Cover.StepKit] (x y : G.V) (L : Levels) (d : ℕ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in atTop, ∀ R : Race G J L s,
      ∃ S : R.Coil d x y, OnBudget R C ε S := by
  obtain ⟨C,hC,h⟩ := Cover.StepKit.steps G.L G.emb {G.pt x, G.pt y}
  have heL := L.epos
  have hw := L.wide
  refine ⟨C,hC,?_⟩
  generic_point s =>
    have hs := event_here s (eventually_ge_atTop 1)
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    intro R
    obtain ⟨S,hS⟩ := h R.deg_pos R.split R.reg
      _ (by simp) (G.regular x) _ (by simp) (G.regular y)
      (L.depth s d) (depth_pos hs) ((ε/4)/s^d) (by positivity)
      (div_le_one_of_le₀ (by linarith [one_le_pow₀ hs' (n:=d)]) (by positivity))
    rw [Cover.deg_map] at hS
    refine ⟨S, ⟨_, ?_, _, ?_, hS⟩⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [Levels.depth, Levels.jets, Nat.cast_pow, pow_add, Nat.cast_mul]
      rw [mul_comm ((s:ℝ)^L.b), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      have : C ≤ ε/4 * (s:ℝ)^L.b := by
        it_suffices_eventually s
        power_grade
      linarith only [this]
    · simp only [Levels.depth, Levels.cost, Nat.cast_pow]
      have hsize : (R.A.deg : ℝ) ≤ (s:ℝ)^L.e := by exact_mod_cast R.size
      calc
        _ ≤ C * (s:ℝ)^(L.b+d) * log ((s:ℝ)^L.e + (s:ℝ)^L.e + 2) /
            ((ε/4)/s^d) := by gcongr
        _ ≤ _ := by
          it_suffices_eventually s
          power_grade

private def packed (hs : 0 < s) (S : R.Coil d x y) : R.Mat x y :=
  run (depth_ge hs) (G.pt x - G.pt y)
    (R.amp.rep (T.H x)) (R.amp.rep (T.I y)) S

private lemma central (hs : 0 < s) (S : R.Coil d x y) {σ M}
    (hc : R.Central T σ M) :
    acts _ _ M * (packed T R hs S).map σ = (packed T R hs S).map σ * acts _ _ M := by
  rw [packed, map_run, Amp.map_rep, Amp.map_rep]
  exact acts_run _ _ (hc x).1 (hc y).2 _

private lemma rank_mul {r : ℝ}
    (hr : r ≤ (R.A.deg * ((ε/2) * L.jets s) : ℝ)) :
    r * Fintype.card R.Y ≤ (ε/2) * R.count := by
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  rw [Race.count]; exact le_of_eq (by ring)

private lemma cheap_band {F : Matrix J J (PowerSeries qbar)} (h : SeriesCheap F)
    (G : Ground p) (x : G.V) (ha : 0 < L.a) (d : ℕ) (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ R : Race G J L s, ∀ n ≤ 2*L.depth s d,
      SmallHeight (ε * L.cost s d) (band (R.Sheet x) n (R.amp.rep F)) := by
  obtain ⟨K,hK,hF⟩ := h
  have hw := L.wide
  generic_point s =>
    intro R n hn
    apply height_band
    refine (R.amp.height hK.le hF n).trans ?_
    generalize hD : L.degree s = D
    have := Real.log_natCast_nonneg D
    calc
      _ ≤ D + (D:ℝ) + (2:ℝ) * L.depth s d +
        ((D:ℝ)*K + K*((2:ℝ)*L.depth s d)*(1+log D)) := by
          have : (n:ℝ) ≤ (2:ℝ) * L.depth s d := by exact_mod_cast hn
          gcongr
      _ ≤ _ := by
        simp only [← hD, Levels.degree, Levels.cost, Levels.depth, Nat.cast_pow]
        it_suffices_eventually s
        power_grade

private lemma overhead (L : Levels) (d : ℕ) (he : 0 < ε) :
    ∀ᶠ s in atTop, L.overhead s (2*L.depth s d) ≤ ε * L.u s := by
  have := L.wide
  have := L.epos
  simp only [Levels.overhead, Levels.u, Levels.depth, Nat.cast_pow]
  power_grade

private lemma cheap (x y : G.V) (ha : 0 < L.a) (d : ℕ) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ s in atTop, ∀ hs : 0 < s, ∀ (R : Race G J L s) (S : R.Coil d x y),
      OnBudget R C ε S → SmallHeight (ε * L.cost s d) (packed T R hs S) := by
  have hw := L.wide
  have := height_nonneg (G.pt x - G.pt y)
  have h : ∀ᶠ s in atTop,
      (1 + height (G.pt x - G.pt y))*L.depth s d ≤ ε/7 * L.cost s d := by
    simp only [Levels.cost, Levels.depth, Nat.cast_pow]
    power_grade
  have he' : 0 < ε/7 := by positivity
  filter_upwards [h, cheap_band (T.cheapH x) G x ha d he',
    cheap_band (T.cheapI y) G y ha d he', overhead L d he']
    with s h hh hi hover hs R S hS
  obtain ⟨_,_,_,hbudget,hS⟩ := hS.good
  have hov := hover.trans (mul_le_mul_of_nonneg_left (L.u_le_cost s d hs) he'.le)
  rw [show ε * L.cost s d = 7 * (ε/7 * L.cost s d) by ring]
  have hm := depth_pos (L := L) (d := d) hs
  exact height_run _ h
    (hh R _ (le_of_eq rfl))
    (hi R _ (by omega))
    (smallHeight_iff.mpr (hS.height.trans hbudget))
    ((R.log_wire _ (mul_pos (show 0 < 2 by decide) hm) (by simp)).trans hov)
    ((R.log_wire _ hm (by linarith)).trans hov)

private lemma small_fixed {K : Type} [SeminormedCommRing K] [NormOneClass K]
    (F : Matrix J J K) (G : Ground p) (L : Levels) (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ R : Race G J L s, MatSmall (ε * L.u s) (R.amp.rep F) := by
  obtain ⟨a,ha⟩ := Finite.exists_le (fun i : J × J => ‖F i.1 i.2‖)
  have h : MatSmall |a| F := fun i j => (ha (i,j)).trans
    ((le_abs_self _).trans (by linarith [Real.add_one_le_exp |a|]))
  have hw := L.wide
  have he' : ∀ᶠ s in atTop, L.degree s * (1 + |a|) ≤ ε * L.u s := by
    simp only [Levels.degree, Levels.u, Nat.cast_pow]
    power_grade
  filter_upwards [he'] with s hle R i j
  exact (R.amp.small (abs_nonneg _) h i j).trans (Real.exp_le_exp.mpr hle)

/-! ### Disk -/

set_option backward.isDefEq.respectTransparency false in
open PowerSeries in
private lemma disk_good (L : Levels) (x y : G.V) (d : ℕ) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ s in atTop, ∀ hs : 0 < s, ∀ (R : Race G J L s) (S : R.Coil d x y),
      OnBudget R C ε S → ∀ σ (h : G.FinitePlace σ),
      R.Linked ε (L.acc s d) ((packed T R hs S).map σ) (R.diskIdeal T h x y) := by
  have hw := L.wide
  have ht := G.tpos
  have ha : ∀ᶠ s in atTop, ε * L.u s + 2 * L.acc s d ≤ G.t/2 * L.depth s d := by
    simp only [Levels.depth, Levels.acc, Levels.u, Nat.cast_pow]
    power_grade
  filter_upwards [small_fixed (T.diskH x) G L he, small_fixed (T.diskI y) G L he,
    small_fixed (T.B x y) G L he, ha] with s hH hK hB ha hs R S hS σ h
  apply link_of_small
  · exact (((small_permMat _).kronecker (hB R)).kronecker MatSmall.one).mono (by simp)
  rw [packed, map_run, map_sub, h.pt, h.pt, ← neg_sub (G.w y),
    Amp.map_rep, Amp.map_rep, T.finiteH h, T.finiteI h]
  have hforget (M : Matrix J J (Tate ℂ_[p] G.r)) :
      R.amp.rep (M.map Tate.forget) = (R.amp.rep M).map Tate.forget :=
    (R.amp.map_rep Tate.forget.toRingHom M).symm
  rw [hforget, hforget]
  obtain ⟨r,hr,H,_,hS⟩ := hS.good
  have er : r * Fintype.card R.Y ≤ ε * R.count :=
    (rank_mul R hr).trans (mul_le_mul_of_nonneg_right (by linarith only [he]) R.count_nonneg)
  unfold Race.diskIdeal
  refine (disk_run (r := G.r) ht.le le_rfl G.r_lt.le (G.close_r x y) (G.close x y)
    rfl _ (small_permMat _) (hH R) (hK R) ?_ ?_).mono er (by linarith only [ha])
  · change R.amp.rep (T.diskI y) *
      (R.amp.rep (T.diskH x)).map (Tate.translate (G.close_r x y)).toRingHom = _
    rw [Amp.map_rep, ← map_mul, Amp.map_rep]
    exact congrArg R.amp.rep (T.shift x y)
  · have e := hS.disk (R.connect h x y).isDiskEquiv R.unit
      (by rw [h.pt]; exact G.int x) (by rw [h.pt,h.emb]; exact G.disk x)
      ht (by rw [h.pt, h.pt]; exact G.close x y)
    rw [h.pt, h.pt] at e
    convert! e using 2
    ext
    simp [permMat,Race.diskEquiv]

/-! ### Archimedean transfer as input to continuation -/

private def X (s : ℕ) : ℝ := (s : ℝ)^20

private def testSize (s : ℕ) : ℝ := (X s)^20

private lemma gradeX : PowerGrade 20 X := PowerGrade.power 20

private lemma gradeSize : PowerGrade 400 testSize := gradeX.pow 20

private lemma size_lower (hs : 0 < s) : 1 ≤ testSize s :=
  one_le_pow₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ s from hs)))

private def pairZ (x y : G.V) : ℕ → U G.marks
  | 0 => G.z x
  | _+1 => G.z y

private def Mild {I : Type} [Fintype I] [DecidableEq I] {P : Finset ℂ}
    (s : ℕ) (F : System P I) (a : ℝ) : Prop :=
  ∀ {x y}, Edge (exp (testSize s)) x y → MatSmall a (F.T (direct x y))

private lemma mild_tensor (L : Levels) (d : ℕ) :
    ∀ᶠ s in atTop, ∀ (R : Race G J L s),
      Mild s (R.amp.system T.c) ((L.depth s d : ℝ) / testSize s / 2) := by
  obtain ⟨N,hN⟩ := T.growth
  have hw := L.wide
  have hg := gradeSize
  generic_point s =>
    have hs := event_here s (eventually_gt_atTop 0)
    have hb := size_lower hs
    intro R x y h
    refine (R.amp.small (by positivity) (hN _ hb h)).mono ?_
    calc
      _ ≤ (L.degree s : ℝ) * (1 + testSize s * (N + (1:ℝ))) := by gcongr; simp
      _ ≤ _ := by
        simp only [Levels.depth, Levels.degree, Nat.cast_pow]
        it_suffices_eventually s
        power_grade

private structure Room (d : ℕ) (C ε : ℝ) : Prop where
  complexity : C * (log (R.A.deg + 2) + testSize s) ≤ L.depth s d / testSize s / 2
  card : (C * R.A.deg) * Fintype.card R.Y ≤ exp (L.depth s d / testSize s)
  rank : (C * R.A.deg) * Fintype.card R.Y * (L.depth s d : ℝ) / X s ≤ ε/2 * R.count

private lemma room (G : Ground p) (J : Type) [DecidableEq J] [Fintype J] (L : Levels)
    (hd : d ≤ 4) (hC : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ R : Race G J L s, Room R d C ε := by
  have heL := L.epos
  have hw := L.wide
  have hg := gradeSize
  have hg' := gradeX
  generic_point s =>
    have hs := event_here s (eventually_gt_atTop 0)
    intro R
    have hz : (R.A.deg : ℝ) ≤ (s:ℝ)^L.e := by exact_mod_cast R.size
    constructor
    · calc
        _ ≤ C * (log ((s:ℝ)^L.e + 2) + testSize s) := by gcongr
        _ ≤ _ := by
          simp only [Levels.depth, Nat.cast_pow]
          it_suffices_eventually s
          power_grade
    · calc
        _ ≤ exp (log (C * (s:ℝ)^L.e) + L.degree s) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
          exact mul_le_mul (by gcongr) R.amp.card (by positivity) (by positivity)
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          simp only [Levels.degree, Levels.depth, Nat.cast_pow]
          it_suffices_eventually s
          power_grade
    · have h : C * (L.depth s d : ℝ) / X s ≤ ε/2 * L.jets s := by
        simp only [Levels.depth, Levels.jets, Nat.cast_pow]
        it_suffices_eventually s
        power_grade
      unfold Race.count
      convert! mul_le_mul_of_nonneg_left h
          (show (0:ℝ) ≤ R.A.deg * (Fintype.card R.Y : ℝ) by positivity) using 1 <;> ring

private def Primed (hs : 0 < s) {σ} (h : G.Arch σ) (d : ℕ) (ε : ℝ) (A : R.Mat x y) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (F : System G.marks I) (a : Matrix I (R.Sheet x × R.Y) ℂ)
    (b : Matrix (R.Sheet y × R.Y) I ℂ), ∃ M,
    Fintype.card I ≤ exp (L.depth s d / testSize s) ∧
    Mild s F (L.depth s d / testSize s) ∧
    MatSmall (L.depth s d / testSize s) a ∧
    MatSmall (L.depth s d / testSize s) b ∧
    Fintype.card I * (L.depth s d : ℝ) / X s ≤ ε/2 * R.count ∧
    (∀ γ : πpath (G.z x) (G.z y), b * F.T γ * a = R.archTensor T h γ) ∧
    LowRank (ε/2 * R.count) (M - F.fullG (L.depth s d) 1 (pairZ x y) a b) ∧
    A.map σ = crop (depth_ge hs) (cut ((G.z x : ℂ) - G.z y) M)

private lemma primed (x y : G.V) (L : Levels)
    (hd : d ≤ 4) (hC : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ hs : 0 < s, ∀ (R : Race G J L s) (S : R.Coil d x y),
      OnBudget R C ε S → ∀ σ (h : G.Arch σ),
      Primed T R hs h d ε (packed T R hs S) := by
  filter_upwards [room G J L hd hC he, mild_tensor T L d] with s hroom hm hs R S hS σ h
  obtain ⟨hc,hcard,hrk⟩ := hroom R
  obtain ⟨r,hr,_,_,hS⟩ := hS.good
  let z := pairZ x y
  obtain ⟨n,F,a,b,hn,hmv,ha,hb,hg,hk⟩ :=
    hS.arch σ R.hc h.emb z (h.pt x) (h.pt y)
  have hcard' : (Fintype.card (Fin n × R.Y) : ℝ) ≤
      C * R.A.deg * Fintype.card R.Y := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (Fintype.card R.Y))
  have hX := size_lower hs
  have hd' : 0 ≤ (L.depth s d : ℝ) / testSize s := by positivity
  have hsmall : C * log (R.A.deg + 2) + 0 ≤ L.depth s d / testSize s := by
    linarith only [hc, hd', mul_nonneg (show 0 ≤ C by positivity)
      (show 0 ≤ testSize s by positivity)]
  let sys := R.amp.system T.c
  refine ⟨_, _, _, tensorSystem F sys, a ⊗ₖ 1, b ⊗ₖ 1,
    enrich (sys.H (z 0)) (sys.I (z 1)) (S.map σ),
    hcard'.trans hcard, ?_, (ha.kronecker MatSmall.one).mono hsmall,
    (hb.kronecker MatSmall.one).mono hsmall, ?_, ?_, ?_, ?_⟩
  · intro v w h
    exact (((hg _ (by positivity) h.source h.target _).mono hc).kronecker (hm R h)).mono
      (by linarith only)
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard' (by positivity)) (by unfold X; positivity)).trans hrk
  · intro γ
    change _ * (F.T γ ⊗ₖ sys.T γ) * _ = _ ⊗ₖ sys.T γ
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,mul_one]
    congr 1
    ext i j
    rw [permMat_apply]
    exact hmv γ i j
  · rw [← enrich_fullG]
    exact (lowRank_enrich _ _ hk).mono (rank_mul R hr)
  · unfold sys
    rw [packed,map_run,map_sub,h.pt,h.pt,Amp.map_rep,Amp.map_rep,T.archH h,T.archI h,
      Amp.system_H,Amp.system_I]
    rfl

/-! ### Continuation -/

private def Modelled {σ} (h : G.Arch σ) (ε : ℝ)
    (γ : πpath (G.z x) (G.z y)) (A : R.Mat x y) : Prop :=
  ∃ M ∈ allowed _ _ (R.carriers T h x y ε),
    Near (ε * R.count) (-2 * L.loc s) (A.map σ) M ∧
    MatSmall (-3 * L.u s) (M - R.archTensor T h γ ⊗ₖ 1)

private structure Margins (G : Ground p) (L : Levels) (s d : ℕ)
    (B ε : ℝ) (x y : G.V) : Prop where
  size : testSize s ≤ L.depth s d
  near : - X s * L.depth s d + (1 + ‖(G.z x : ℂ) - G.z y‖)*L.depth s d +
    L.overhead s (2 * L.depth s d) ≤ -2 * L.loc s
  coarse : -(1:ℝ) * L.depth s d ≤ -3 * L.u s
  radius : 4 * B ≤ s
  length : (⌈testSize s⌉₊ : ℝ) ≤ ε * s^401

private lemma margins (L : Levels) (B : ℝ) (he : 0 < ε) (d : ℕ) (x y : G.V) :
    ∀ᶠ s in atTop, Margins G L s d B ε x y := by
  have hw := L.wide
  have hg := gradeX
  have hg' := gradeSize
  generic_point s =>
    have hover := event_here s (overhead L d zero_lt_one)
    constructor
    · simp only [Levels.depth, Nat.cast_pow]
      it_suffices_eventually s
      power_grade
    · have h : (1 + ‖(G.z x : ℂ) - G.z y‖) * L.depth s d + L.u s + 2*L.loc s ≤
          X s * L.depth s d := by
        simp only [Levels.depth, Nat.cast_pow, Levels.loc, Levels.u]
        it_suffices_eventually s
        power_grade
      linarith only [hover,h]
    · rw [neg_mul, neg_mul, neg_le_neg_iff]
      simp only [Levels.depth, Levels.u, Nat.cast_pow]
      it_suffices_eventually s
      power_grade
    · it_suffices_eventually s
      exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    · it_suffices_eventually s
      power_grade

private lemma modelled (continuation : ContinuationClaim) (L : Levels)
    (B : ℝ) (hg : Geometry G.marks B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : G.V), Chain B δ 1 (pairZ x y) →
      ∀ (d : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ s in atTop, ∀ hs : 0 < s, ∀ (R : Race G J L s) (A : R.Mat x y)
        σ (h : G.Arch σ),
        Primed T R hs h d ε A →
        Modelled T R h ε (direct (G.z x) (G.z y)) A := by
  obtain ⟨δ,hδ,hc⟩ := continuation B 1 hg.large le_rfl
  refine ⟨δ,hδ,fun x y chain d ε he => ?_⟩
  obtain ⟨C,_,hc⟩ := hc 1
  filter_upwards [(gradeX.tendsto (by decide)).eventually hc, margins L B he d x y] with
    s hc hm hs R A σ h hP
  obtain ⟨I,_,_,F,a,b,M,card,mild,ha,hb,rank,comp,hk,pack⟩ := hP
  have hcont := hc (L.depth s d) hm.size hg F _ chain a b card mild ha hb
  let γ := path 1 (pairZ x y)
  rw [show b * F.T γ * a = R.archTensor T h γ from comp γ] at hcont
  obtain ⟨W,hW,hclose,hnear⟩ :=
    low_model (depth_ge hs) hcont hk (norm_nonneg ((G.z x : ℂ) - G.z y))
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hγ : γ = direct (G.z x) (G.z y) :=
    Path.Homotopic.Quotient.trans_refl _
  rw [← hγ]
  refine ⟨W, allowed_mono ?_ hW, ?_, hclose.mono hm.coarse⟩
  · rintro _ ⟨γ', short,rfl⟩
    exact ⟨γ', _, hm.length,
      short.mono_radius (by linarith only [hg.large]) hm.radius, comp γ'⟩
  · rw [pack]
    refine hnear.mono (by linarith only [rank]) ?_
    refine le_trans (add_le_add le_rfl ?_) hm.near
    exact R.log_wire x (mul_pos (by decide) (depth_pos hs)) (by simp [len])

private lemma arch_loc (L : Levels) (he : 0 < ε) (γ : πpath (G.z x) (G.z y)) :
    ∀ᶠ s in atTop, ∀ (R : Race G J L s) (A : R.Mat x y) σ (h : G.Arch σ),
      Modelled T R h ε γ A →
      (∃ B ∈ allowed _ _ (R.carriers T h x y ε), R.Linked ε (L.loc s) (A.map σ) B) ∧
      R.Linked ε (L.u s) (A.map σ) (R.archTensor T h γ ⊗ₖ 1) := by
  have hw := L.wide
  have hsmall := small_fixed (T.c.T γ) G L (show 0 < ε/2 by positivity)
  have hl : ∀ᶠ s in atTop, 2 ≤ ε * L.u s := by unfold Levels.u; power_grade
  filter_upwards [hsmall, hl, eventually_ge_atTop 1] with s hsmall hl hs R A σ h m
  obtain ⟨B,hB,hn,hc⟩ := m
  have hI : MatSmall (ε/2 * L.u s) (R.archTensor T h γ ⊗ₖ
      (1 : Matrix (Fin (L.jets s)) (Fin (L.jets s)) ℂ)) :=
    (((small_permMat _).kronecker (hsmall R)).kronecker MatSmall.one).mono (by simp)
  have hu := L.u_nonneg s
  refine ⟨⟨B, hB, link_of_small ?_ (hn.mono le_rfl (by linarith))⟩,
    link_of_small (hI.mono (by linarith)) ?_⟩
  · have ha := hc.add hI
    rw [sub_add_cancel] at ha
    refine ha.mono ?_
    rw [← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith only [hu,hl]
  · refine (hn.trans hc.near).mono (by simp) ?_
    rw [← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith only [hu,hl,L.u_le_loc s hs]

/-! ### Compose -/

private lemma edge [Cover.StepKit] (co : ContinuationClaim) (ha : 0 < L.a)
    (B : ℝ) (hg : Geometry G.marks B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : G.V), Chain B δ 1 (pairZ x y) →
      Wired T L (direct (G.z x) (G.z y)) := by
  obtain ⟨δ,hδ,hm⟩ := modelled T co L B hg
  refine ⟨δ,hδ,?_⟩
  intro x y chain d hd ε he he'
  obtain ⟨C,hC,hstep⟩ := exists_step J x y L d he he'
  filter_upwards [hstep, cheap T x y ha d he C, disk_good T L x y d he C,
    primed T x y L hd hC he, hm x y chain d ε he, arch_loc T L he (direct (G.z x) (G.z y)),
    eventually_gt_atTop 0] with s hstep cheap' disk' hp hm ha hs R
  obtain ⟨S,hS⟩ := hstep R
  have hc σ h := ha R _ σ h (hm hs R _ σ h (hp hs R S hS σ h))
  exact ⟨_, ⟨⟨cheap' hs R S hS, fun h => (hc _ h).1⟩, (hc _ G.arch).2,
    fun h => disk' hs R S hS _ h, central T R hs S⟩⟩

private lemma chain_wired {B δ : ℝ}
    (h : ∀ (x y : G.V), Chain B δ 1 (pairZ x y) →
      Wired T L (direct (G.z x) (G.z y)))
    (n : ℕ) (w : ℕ → G.V) (hw : Chain B δ (n+1) (G.z ∘ w)) :
    Wired T L (x := w 0) (y := w (n+1)) (path (n+1) (G.z ∘ w)) := by
  have head (n : ℕ) (w : ℕ → G.V) (hw : Chain B δ (n+1) (G.z ∘ w)) :
      Wired T L (direct (G.z (w 0)) (G.z (w 1))) := by
    apply h
    constructor
    · intro i hi
      interval_cases i
      · exact hw.inCore (Nat.zero_le _)
      · exact hw.inCore (by omega : 1 ≤ n+1)
    · intro i hi
      interval_cases i
      exact hw.dist_le (Nat.zero_lt_succ n)
  induction n generalizing w with
  | zero =>
    simp only [path, Path.Homotopic.Quotient.trans_refl]
    exact head 0 w hw
  | succ n ih =>
    refine (head _ w hw).trans (ih (fun i => w (i+1)) ?_)
    exact ⟨fun hi => hw.inCore (Nat.succ_le_succ hi), fun hi => hw.dist_le (Nat.succ_lt_succ hi)⟩

/-- Uniform gates for any path. -/
@[expose] public def Wiring : Prop :=
  ∀ {p} [Fact p.Prime] {G : Ground p} {J} [DecidableEq J] [Fintype J]
    (T : Track G J) {L : Levels}, 0 < L.a → ∀ {x y : G.V} (γ : πpath (G.z x) (G.z y)),
    Wired T L γ

public theorem Wiring.assemblyStep [Cover.StepKit] (co : ContinuationClaim) : Wiring := by
  intro p _ G J _ _ T L ha x y γ
  have hd : Dense (U G.marks) := by simpa [U, Set.sdiff_eq] using dense_univ.sdiff_finset G.marks
  have tr := eventually_tracing (hd.denseRange_val.comp G.dense continuous_subtype_val)
    (a := x) (b := y) rfl rfl γ
  obtain ⟨B,hg,tr⟩ := ((eventually_geometry G.marks).and tr).exists
  obtain ⟨δ,hδ,h⟩ := edge T co ha B hg
  obtain ⟨n, w, hx, hy, z, hz, chain, trace⟩ :=
    ((tendsto_add_atTop_nat 1).eventually (tr δ hδ)).exists
  have ez : z = G.z ∘ w := funext fun i => Subtype.ext (hz i).symm
  subst z x y
  have e : path (n+1) (G.z ∘ w) = γ := trace.path_eq.trans γ.cast_rfl_rfl
  rw [← e]
  exact chain_wired T h n w chain

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetTranspose
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetPrescription

/-!
# Meromorphic jet multipliers: pole and coefficient bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Real (exp log)
open MatrixApprox

open Line

variable [IsSurface S] {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}
variable {p m n : ℕ}

/-- Not a port center. -/
def ClearOf (P : ι → Port S) (x : S) : Prop :=
  ∀ j, x ≠ (P j).center

/-- Holds the pole budget n. -/
structure PoleBounds (L : Line S) (P : ι → Port S) (n : ℕ) (f : S → ℂ) : Prop where
  port (i : ι) : L.Low f (P i).center (-n)
  away (x : S) : ClearOf P x → L.Safe f x

lemma PoleBounds.mono (hf : PoleBounds L P n f) (h : n ≤ m) :
    PoleBounds L P m f :=
  ⟨fun i => (hf.port i).mono (by omega),hf.away⟩

lemma Line.Low.pow {k : ℤ} (hf : (bare S).Low f x k) (n : ℕ) :
    (bare S).Low (f^n) x (n*k) := by
  induction n with
  | zero => simpa using (bare_frame (S := S) (x := x)).step.low
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.mul hf

abbrev portCoef (p : Port S) (k : ℤ) := cf (coord p) p.center 1 k

lemma beam_shift {a e : S → ℂ} (hh : Coord h x) (he : L.Frame e x)
    (ha : (bare S).Mero a x) (i k : ℤ) :
    cf h x e i (a * mono h x e k) = cf h x 1 (i-k) a := by
  rw [cf_eq,ls_mul hh he ha (step_mono hh he k).mero,ls_mono hh he,HahnSeries.coeff_mul_single,mul_one,cf_eq]

/-- Every port coefficient is bounded by the supremum on |z|=1. -/
lemma port_bound {p : Port S} (hp : p.sound) (hf : (bare S).Low f p.center (-n))
    (ha : ∀ x ∈ p.disk, x ≠ p.center → HolAt f x)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f (place p z)‖ ≤ B) (k : ℤ) :
    ‖portCoef p k f‖ ≤ B := by
  have hh := centerCoord hp
  by_cases hk : k < -n
  · rw [portCoef,hf.zero hh bare_frame hk,norm_zero]; exact hB
  let g := f * mono (coord p) p.center 1 n
  let a := (bare S).mend g
  have hg : (bare S).Safe g p.center :=
    (hf.mul (step_mono hh bare_frame (n : ℤ)).low).mono (by omega)
  have he (x : S) (hx : x ∈ p.disk) (hn : x ≠ p.center) : (bare S).Regular g x := by
    unfold g mono
    rw [mul_one,zpow_natCast]
    exact bare_reg.mpr ((ha x hx hn).mul (((diskCoord hp hx).1.sub hol_const).pow n))
  have hr (x : S) (hx : x ∈ p.disk) : (bare S).Regular a x := by
    obtain rfl|hn := eq_or_ne x p.center
    · exact hg.mend
    · exact (he x hx hn).safe.mend
  obtain ⟨l,hl⟩ : ∃ l : ℕ, k = l - (n:ℤ) := ⟨(k+n).toNat,by omega⟩
  rw [hl,portCoef,← beam_shift hh bare_frame hf.mero,
    ← cf_congr hh hg.mero.mend_eq,
    portTaylor (hp.disk_target p.center_mem_disk) (coord_center hp) bare_frame hg.mend l]
  refine (OAI.Analysis.norm_taylorCoefficient_le zero_lt_one ?_ ?_ l (C := B)).trans (by simp)
  · intro z hz
    have h := mem_closedBall_zero_iff.mp hz
    exact (bare_frame.read _ (unitDeck hp h)).mp (hr _ (placeUnit p h))
  · intro z hz
    have hu : ‖z‖ = 1 := by simpa using hz
    have h := coord_place (unitDeck hp hu.le)
    have hn : place p z ≠ p.center := by
      intro e
      rw [e,coord_center hp] at h
      simp [← h] at hu
    rw [Function.comp_apply, div_one, (he _ (placeUnit p hu.le) hn).mend_eq]
    simpa [g,mono,delta,
      coord_center hp,h,hu] using hb z hu

/-- Multiplier stamp. -/
structure Seal (t : Scope S) (P : ι → Port S) (x : S) (p q : ℕ) (C : ℝ)
    (a : S → ℂ) : Prop where
  low : PoleBounds (bare S) P q a
  near : (bare S).Low (a - delta t.height x ^ p) x (2*p)
  bill (i : ι) (k : ℤ) : ‖portCoef (P i) k a‖ ≤ exp (C*p)

lemma Seal.loosen {q : ℕ} {C D : ℝ} (H : Seal t P x p q C f) (hq : q ≤ n) (h : C ≤ D) :
    Seal t P x p n D f :=
  ⟨H.low.mono hq, H.near, fun i k => (H.bill i k).trans (by gcongr)⟩

lemma clear_coord [Finite ι] [CompactSpace S] (hx : x ∈ wet P) :
    ∃ f, Coord f x ∧ (∀ y, ClearOf P y → HolAt f y) ∧
      ∃ n : ℕ, ∀ i, (bare S).Low f (P i).center (-n) := by
  let U := {y | y ∈ bay P → ¬ ClearOf P y}
  have hu : Hits U := by
    intro y
    by_cases h : y ∈ bay P
    · obtain ⟨i,hi⟩ := h
      exact ⟨_,hi,fun _ hn => hn i rfl⟩
    exact ⟨y,mem_connectedComponent,fun hy => (h hy).elim⟩
  obtain ⟨d,hd,hd'⟩ := hu.small
  obtain ⟨f,hf,hm,hr⟩ := needle_coord hd
    (show x ∉ d from fun h => hd' h hx.1 (wet_ne hx))
  let g := (bay P).indicator f
  have inside y (hy : y ∈ bay P) : f =ᶠ[𝓝 y] g :=
    ((bay_clopen P).isOpen.eventually_mem hy).mono fun _ h => (indicator_of_mem h f).symm
  have e := inside x hx.1
  -- As Restore Coord.congr (avoid extra import dependency)
  refine ⟨g,coord_iff.mpr ⟨hol_congr hf.1 e, by rw [← dh_congr e]; exact hf.dh_ne⟩,
    fun y h => ?_, ?_⟩
  · by_cases hy : y ∈ bay P
    · exact hol_congr (hr y (fun hd => hd' hd hy h)) (inside y hy)
    exact hol_congr hol_const (((bay_clopen P).compl.isOpen.eventually_mem hy).mono
      fun _ h => (indicator_of_notMem h f).symm)
  refine Eventually.exists (f := atTop) (eventually_all.mpr (fun i => ?_))
  obtain ⟨k,hk⟩ := (hm (P i).center).low
  filter_upwards [eventually_ge_atTop (-k).toNat] with n hn
  exact (hk.mono (by omega)).congr
    ((inside _ ⟨i,mem_connectedComponent⟩).filter_mono nhdsWithin_le_nhds)

lemma seal_of_values (H : Legal P) {C : ℝ}
    (ha : ∀ y, ClearOf P y → HolAt f y)
    (hb : ∀ y ∈ wet P, ‖f y‖ ≤ exp (C*p))
    (hp : ∀ i, (bare S).Low f (P i).center (-n))
    (hn : (bare S).Low (f - delta t.height x ^ p) x (2*p)) :
    Seal t P x p n C f := by
  refine ⟨⟨hp, fun y hy => bare_safe (ha y hy)⟩,hn,fun i k =>
    port_bound (H.sound i) (hp i) (fun y hy ne => ha y ?_) (Real.exp_pos _).le
      (fun z hz => hb _ (placeWet (b := 0) ?_ i hz.ge (by simp [hz]))) k⟩
  · intro j
    obtain rfl | h := eq_or_ne i j
    · exact ne
    exact disk_sep H h hy
  · simpa

private lemma roll (H : Legal P)
    (hf : Coord f x) (ht : Coord t.height x)
    (ha : ∀ y, ClearOf P y → HolAt f y)
    {B C : ℝ} (hB : 0 < B)
    (hb : ∀ y ∈ wet P, ‖delta f x y‖ ≤ exp B)
    (hm : ∀ i, (bare S).Low f (P i).center (-n))
    (hc : MatSmall (C*(2*p)) (lens ⟨1,f⟩ ⟨1,t.height⟩ x (2*p)))
    (hp : 0 < p) :
    ∃ a, Seal t P x p (2*n*p) ((C+B+1)*2) a := by
  let F : Scope S := ⟨1,f⟩
  let u := delta t.height x ^ p
  have hu : (bare S).Safe u x := bare_safe (ht.center.1.pow p)
  have h : Glass (bare S) F x := ⟨hf,bare_frame⟩
  refine ⟨F.head x (2*p) u, seal_of_values H (fun y hy => ?_) (fun y hy => ?_) (fun i => ?_) ?_⟩
  · refine bare_reg.mp (regular_sum fun i _ => Regular.smul ?_ _)
    simp only [Scope.beam,mono,zpow_natCast,F,mul_one]
    exact bare_reg.mpr (((ha y hy).sub hol_const).pow _)
  · rw [Scope.head,Finset.sum_apply]
    refine (norm_sum_le_exp (a := C*(2*p)+B*(2*p)) ?_).trans ?_
    · intro i
      have hi : ‖F.C x i.val u‖ ≤ exp (C*(2*p)) := by
        simpa only [lens, Matrix.of_apply, Scope.beam, mono, zpow_natCast, mul_one]
          using hc i ⟨p, by omega⟩
      rw [Pi.smul_apply,smul_eq_mul]
      refine norm_mul_le_exp hi ?_
      simp only [F,Scope.beam,mono,zpow_natCast,mul_one,Pi.pow_apply,norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hb y hy) _).trans ?_
      rw [← Real.exp_nat_mul,mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) hB.le)
    · rw [Fintype.card_fin]
      push_cast
      exact Real.exp_le_exp.mpr (by linarith only [Real.log_le_self (by positivity : 0 ≤ 2*(p:ℝ))])
  · have hf' : (bare S).Low (delta f x) (P i).center (-n) :=
      (hm i).sub ((bare_safe hol_const).mono (by omega))
    refine low_sum fun j _ => Low.smul ?_ _
    simp only [Scope.beam,mono,zpow_natCast,F,mul_one]
    apply (hf'.pow j.val).mono
    push_cast
    nlinarith only [show (j.val:ℤ) ≤ 2*p by exact_mod_cast j.isLt.le, Int.natCast_nonneg n]
  · simpa [u] using (h.head_low hu (2*p)).neg

lemma seals [Finite ι] [CompactSpace S] (H : Legal P)
    (ht : ∀ y ∈ wet P, Coord t.height y) :
    ∃ q : ℕ, 0 < q ∧ ∀ y ∈ wet P, ∀ p > 0, ∃ a, Seal t P y p (q*p) q a := by
  have hk := (leaky_wet H).compact
  suffices hs : ∀ᶠ q : ℕ in atTop, ∀ y ∈ wet P, y ∈ wet P →
      ∀ p > 0, ∃ a, Seal t P y p (q*p) q a by
    obtain ⟨q,hq,h⟩ := ((eventually_gt_atTop 0).and hs).exists
    exact ⟨q,hq, fun y hy => h y hy hy⟩
  apply evGlobal hk
  intro x hx
  obtain ⟨f,hf,ha,n,hm⟩ := clear_coord hx
  obtain ⟨B,hB,hb⟩ := compact_bound (f := fun x => ‖f x‖) hk (fun y hy =>
    (ha y (wet_ne hy)).continuousAt.norm.continuousWithinAt)
  have g : Glass (bare S) ⟨1,t.height⟩ x := ⟨ht x hx,bare_frame⟩
  obtain ⟨C,_,hc⟩ := g.lens (G := ⟨1,f⟩) ⟨hf,bare_frame⟩
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2*n)),
    tendsto_fst.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((C+(B+B)+1)*2))),
    tendsto_snd.eventually hf.eventually,tendsto_snd.eventually hc]
  rintro ⟨q,y⟩ hq hq' hy hcost hw p hp
  have hc' := hcost (2*p)
  push_cast at hc'
  have hb' (z) (hz : z ∈ wet P) : ‖delta f y z‖ ≤ exp (B+B) :=
    (norm_sub_le ..).trans ((add_le_add (hb z hz) (hb y hw)).trans (toExp _))
  obtain ⟨a,hs⟩ := roll H hy (ht y hw) ha (add_pos hB hB) hb' hm hc' hp
  exact ⟨a, hs.loosen (Nat.mul_le_mul_right p hq) hq'⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

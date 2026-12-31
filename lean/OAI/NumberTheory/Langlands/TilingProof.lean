module

public import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.CubeChart.Tiling.TilingGlue
import OAI.NumberTheory.Langlands.MaskBounds
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Charging nominal cost; the net theorem

Convert volume to nominal cost by calibration, letting the distortion
go to 1. We also trim clouds to tighter center membership, and build
auxiliary nets for the outer collar of a mask.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.CubeChart.Tiling

variable {H : Type} {d : ℕ} {I : Type} {l : Filter I}

/-- Choose witnesses for eventual estimates, with error going to zero. -/
private lemma select {X : I → Type} {a : I → ℝ} (ha : Tendsto a l (𝓝[>] 0))
    (P : ∀ i, X i → ℝ → Prop) (mono : ∀ i x, Monotone (P i x))
    (dummy : ∀ i, X i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ x, P i x ε) :
    ∃ x : ∀ i, X i, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, P i (x i) ε := by
  have choose_near (i) : ∃ x, 0 < a i → ∀ ε, 0 < ε →
      (∃ y, P i y ε) → P i x (ε + a i) := by
    let s := {ε | 0 < ε ∧ ∃ y, P i y ε}
    by_cases hj : 0 < a i ∧ s.Nonempty
    · obtain ⟨δ,⟨_,x,hx⟩,lt⟩ := exists_lt_of_csInf_lt hj.2
        (show sInf s < sInf s + a i by linarith [hj.1])
      refine ⟨x,fun _ ε he hy => mono i x ?_ hx⟩
      have le : sInf s ≤ ε := csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨he,hy⟩
      linarith
    · exact ⟨dummy i,fun hi ε he hy => (hj ⟨hi,ε,he,hy⟩).elim⟩
  choose x hx using choose_near
  refine ⟨x,fun ε he => ?_⟩
  filter_upwards [ha (Ioo_mem_nhdsGT (half_pos he)), h _ (half_pos he)]
    with i hi hy
  exact mono i _ (by linarith [show a i < ε/2 from hi.2]) (hx i hi.1 _ (half_pos he) hy)

variable [Group H]

private def Covers (C : CubeChart H d) (s : Set H) (a : ℝ) (P : Cloud H) : Prop :=
  ∀ x ∈ s, ∃ k, (P.center k)⁻¹ * x ∈ C.cube a

private lemma trim {C : CubeChart H d} {s : Set H} {a : ℝ} {P : Cloud H}
    (h : Covers C s a P) :
    ∃ Q : Cloud H, Covers C s a Q ∧ Q.n ≤ P.n ∧ ∀ k, Q.center k ∈ s * (C.cube a)⁻¹ := by
  classical
  let A := {k // P.center k ∈ s * (C.cube a)⁻¹}
  let e := (Fintype.equivFin A).symm
  refine ⟨⟨Fintype.card A,fun j => P.center (e j)⟩, ?_, ?_, fun j => (e j).property⟩
  · intro x hx
    obtain ⟨k,hk⟩ := h x hx
    let z : A := ⟨k,x,hx,_, inv_mem_inv.mpr hk,by simp⟩
    obtain ⟨j,hj⟩ := e.surjective z
    exact ⟨j,show (P.center (e j))⁻¹ * x ∈ _ from by rwa [hj]⟩
  · exact (Fintype.card_subtype_le (fun k => P.center k ∈ s * (C.cube a)⁻¹)).trans
      (Fintype.card_fin _).le

variable [TopologicalSpace H] [MeasurableSpace H]
  {C : CubeChart H d} {ν : Measure H}
  (ok : C.OK ν)
include ok

private lemma ratio {a b : I → ℝ} (hb : Tendsto b l (𝓝[>] 0))
    (h : Tendsto (fun i => b i / a i) l (𝓝 1)) :
    Tendsto (fun i => ν.real (C.cube (b i)) / C.mass (a i)) l (𝓝 1) := by
  have t := ((ok.calibrated.comp hb).mul (h.pow d)).div_const C.c
  rw [one_pow,mul_one,div_self C.pos.ne'] at t
  refine t.congr' ?_
  filter_upwards [pos hb] with i hi
  change ν.real (C.cube (b i)) / b i ^ d * _ / _ = _ / (C.c * _)
  rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos hi d).ne',div_div,mul_comm _ C.c]

-- A unified charge estimate using lower and upper volume costs. We choose
-- stretched or unstretched cubes separately for each bound.
private lemma charge (m : ℝ) {ε : ℝ} (he : 0 < ε)
    {u v : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 1) (𝓝 1)) (hv : Tendsto v (𝓝[>] 1) (𝓝 1)) :
    ∃ r > (1:ℝ), ∀ᶠ a in 𝓝[>] 0, ∀ n : ℕ,
      m ≤ n * ν.real (C.cube (u r * a)) + ε/2 →
      n * ν.real (C.cube (v r * a)) ≤ m + ε/2 →
      |n * C.mass a - m| ≤ ε := by
  let l := (𝓝[>] (1:ℝ)) ×ˢ (𝓝[>] (0:ℝ))
  have ha : Tendsto Prod.snd l (𝓝[>] 0) := tendsto_snd
  let f := fun (w : ℝ → ℝ) (z : ℝ × ℝ) =>
    ν.real (C.cube (w z.1 * z.2)) / C.mass z.2
  have t {w} (hw : Tendsto w (𝓝[>] 1) (𝓝 1)) : Tendsto (f w) l (𝓝 1) := by
    have t : Tendsto (fun z => w z.1) l (𝓝 1) := hw.comp tendsto_fst
    apply ratio ok
    · refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using t.mul (toZero ha), ?_⟩
      filter_upwards [t.eventually (lt_mem_nhds zero_lt_one),pos ha]
        with z h k using mul_pos h k
    · refine t.congr' ?_
      filter_upwards [pos ha] with z h using (mul_div_cancel_right₀ _ h.ne').symm
  have joint : ∀ᶠ z in l, ∀ n : ℕ,
      m ≤ n * ν.real (C.cube (u z.1 * z.2)) + ε/2 →
      n * ν.real (C.cube (v z.1 * z.2)) ≤ m + ε/2 →
      |n * C.mass z.2 - m| ≤ ε := by
    filter_upwards [pos ha,(t hu).eventually (lt_mem_nhds zero_lt_one),
      (t hv).eventually (lt_mem_nhds zero_lt_one),
      ((t hu).const_mul (m-ε)).eventually
        (gt_mem_nhds (show _ < m-ε/2 by linarith)),
      ((t hv).const_mul (m+ε)).eventually
        (lt_mem_nhds (show m+ε/2 < _ by linarith))]
      with z hz pu pv lo hi n hn kn
    have eq (w) : (n * C.mass z.2) * f w z = n * ν.real (C.cube (w z.1 * z.2)) := by
      unfold f
      rw [mul_assoc,mul_div_cancel₀ _ (C.mass_pos hz).ne']
    have lower : m-ε ≤ n * C.mass z.2 :=
      le_of_mul_le_mul_right (lo.le.trans (by rw [eq]; linarith)) pu
    have upper : n * C.mass z.2 ≤ m+ε :=
      le_of_mul_le_mul_right (le_trans (by rw [eq]; exact kn) hi.le) pv
    rw [abs_le]; constructor <;> linarith
  obtain ⟨U,hU,V,hV,H⟩ := mem_prod_iff.mp joint
  obtain ⟨r,hr,rU⟩ := ((show ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r from self_mem_nhdsWithin).and
    (eventually_mem_set.mpr hU)).exists
  exact ⟨r,hr,(eventually_mem_set.mpr hV).mono fun a h => @H (r,a) ⟨rU,h⟩⟩

omit ok in
private lemma cubic : Tendsto (fun r : ℝ => r^3) (𝓝[>] 1) (𝓝 1) := by
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using t.pow 3

private lemma charge_grid (m : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r > (1:ℝ), ∀ᶠ a in 𝓝[>] 0, ∀ n : ℕ,
      m ≤ n * ν.real (C.cube a) →
      n * ν.real (C.cube (a/r^3)) ≤ m + ε/2 →
      |n * C.mass a - m| ≤ ε := by
  have t : Tendsto (fun r : ℝ => (r^3)⁻¹) (𝓝[>] 1) (𝓝 1) := by
    simpa using cubic.inv₀ one_ne_zero
  obtain ⟨r,hr,c⟩ := charge ok m he tendsto_const_nhds t
  refine ⟨r,hr,?_⟩
  filter_upwards [c] with a h n lo hi
  exact h n (by rw [one_mul]; linarith) (by rwa [← div_eq_inv_mul])

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H] [ν.IsHaarMeasure]
  (Ω : Jordan ν)

private lemma pack : C.Pack ν Ω := by
  intro ε he
  obtain ⟨r,hr,c⟩ := charge ok (ν.real Ω) he cubic tendsto_const_nhds
  filter_upwards [c, global_pack ok.toLocal hr Ω _ (half_pos he),
    ok.toLocal.compact_cube.filter_mono nhdsWithin_le_nhds]
    with a c ⟨P,hp,lo⟩ k
  refine ⟨P,c P.n lo ?_,hp.sub,hp.disj⟩
  have b := measure_pack k Ω.isJordan.measure_lt_top.ne P.center
    (fun i => (hp.sub i).trans interior_subset) hp.disj
  rw [Fintype.card_fin] at b
  rw [one_mul]
  linarith

private lemma nets : C.Nets ν Ω := by
  intro I T _ l f side slow t sm se
  have σ : Scales l f side slow := ⟨t,sm,se⟩
  let P := fun i (N : Net H d (side i f) (side i)) (ε : ℝ) =>
    C.Fits Ω (slow i) N ∧
      ∀ u b, |N.count u b * C.mass (side i u) - ν.real Ω| ≤ ε
  have approx (ε) (he : 0 < ε) : ∀ᶠ i in l, ∃ N, P i N ε := by
    obtain ⟨r,hr,c⟩ := charge_grid ok (ν.real Ω) he
    filter_upwards [global_grid ok.toLocal hr σ Ω _ (half_pos he),
      eventually_all.mpr (fun u => (σ.tendsto_side u).eventually c),
      eventually_all.mpr (fun u =>
        (toZero (σ.tendsto_side u)).eventually ok.toLocal.compact_cube),pos t]
      with i ⟨N,fit,hi⟩ c k p
    exact ⟨N,fit,fun u b =>
      c u _ (lower ok.toLocal ν fit p u (k u) b) (hi u b)⟩
  obtain ⟨N,hN⟩ := select t P
    (fun _ _ _ _ le h => ⟨h.1,fun u b => (h.2 u b).trans le⟩)
    (fun _ => ⟨⟨0,Fin.elim0⟩,fun _ => Fin.elim0⟩) approx
  refine ⟨N,(hN 1 zero_lt_one).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr ?_,fun ε he => (hN ε he).mono fun _ h => h.2⟩
  intro ε he
  filter_upwards [hN _ (half_pos he)] with i h
  have b := h.2 f (first ..)
  rw [count_self] at b
  rw [Real.dist_eq]
  exact b.trans_lt (half_lt_self he)

private lemma cover : C.Cover ν Ω := by
  intro ε he
  obtain ⟨r,hr,c⟩ := charge_grid ok (ν.real Ω) he
  have t : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [global_grid ok.toLocal hr (Scales.single t) Ω _ (half_pos he),
    c, (toZero t).eventually ok.toLocal.compact_cube,pos t,
    ok.toLocal.inv_loose 2 (by norm_num)]
    with a ⟨N,fit,hi⟩ c k p inv
  have cov : Covers C Ω a N.toCloud := by
    intro x hx
    obtain ⟨j,_,h⟩ := fit.cover () (first ..) x
      ⟨x,hx,1,ok.toLocal.one_mem (by positivity),mul_one x⟩
    exact ⟨j,h⟩
  obtain ⟨Q,cover,le,mem⟩ := trim cov
  refine ⟨Q,c Q.n ?_ ?_,fun j => mul_subset_mul Subset.rfl inv (mem j), cover⟩
  · simpa using measure_cover ν k Q.center (B := Ω) (fun x hx =>
      (cover x hx).imp fun _ h => mem_smul_set_iff_inv_smul_mem.mpr h)
  · specialize hi () (first ..)
    rw [count_self] at hi
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) measureReal_nonneg) hi

private def collar (C : CubeChart H d) (s : Set H) (b : ℝ) : Set H :=
  ((s * C.cube (10*b)) \ s) * C.cube (4*b)

private lemma small_collar {ε : ℝ} (he : 0 < ε) :
    ∃ B : Jordan ν, ν.real B ≤ ε ∧ ∀ᶠ b in 𝓝[>] 0, collar C Ω b ⊆ B := by
  have k : IsCompact (frontier (Ω : Set H)) :=
    Ω.isJordan.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨U,fu,ou,fin,le⟩ := Plaque.outer (μ := ν) k.measure_ne_top he
  have u : ν.real U ≤ ε := by simpa [Measure.real, Ω.isJordan.null] using le
  obtain ⟨B,ob,fb,bu⟩ := Jordan.exists_between ν k ou fu
  obtain ⟨A,oa,fa,ab⟩ := Jordan.exists_between ν k ob fb
  refine ⟨B,(measureReal_mono (subset_closure.trans bu) fin).trans u,?_⟩
  have sub : closure (Ω : Set H) ⊆ (A : Set H) ∪ interior (Ω : Set H) :=
    fun x hx => or_iff_not_imp_right.mpr fun hn => fa ⟨hx,hn⟩
  have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [
    (toZero (stretch t (show (0:ℝ)<10 by norm_num))).eventually
      (widen ok.toLocal Ω.isJordan.compact (oa.union isOpen_interior) sub),
    (toZero (stretch t (show (0:ℝ)<4 by norm_num))).eventually
      (widen ok.toLocal A.isJordan.compact ob ab)] with b s q
  refine (mul_subset_mul ?_ Subset.rfl).trans q
  rintro x ⟨m,n⟩
  rcases s (mul_subset_mul subset_closure Subset.rfl m) with h|h
  · exact subset_closure h
  · exact (n (interior_subset h)).elim

private lemma boundary : C.Boundary ν Ω := by
  intro I l side slow t sm
  have t' := shorter t sm
  have near : ∀ᶠ i in l,
      collar C Ω (slow i) * (C.cube (side i))⁻¹ ⊆ (Ω : Set H) * C.cube (20*slow i) := by
    filter_upwards [sm,
      ok.toLocal.recenter (stretch t (show (0:ℝ)<10 by norm_num))
        (stretch t (show (0:ℝ)<4 by norm_num)),
      ok.toLocal.recenter (stretch t (show (0:ℝ)<18 by norm_num)) t']
      with i h bc ac
    have sub : collar C Ω (slow i) ⊆ (Ω : Set H) * C.cube (18*slow i) := by
      unfold collar
      refine (mul_subset_mul sdiff_subset Subset.rfl).trans ?_
      rw [mul_assoc]
      exact mul_subset_mul Subset.rfl ((mul_subset_mul Subset.rfl subset_union_left).trans
        (bc.2.trans (C.cube_mono (by linarith))))
    refine (mul_subset_mul sub Subset.rfl).trans ?_
    rw [mul_assoc]
    exact mul_subset_mul Subset.rfl ((mul_subset_mul Subset.rfl subset_union_right).trans
      (ac.2.trans (C.cube_mono (by linarith [h.2]))))
  let P := fun i (Q : Cloud H) (ε : ℝ) =>
    C.Edge Ω (slow i) (side i) Q ∧ Q.n * C.mass (side i) ≤ ε
  have approx (ε) (he : 0 < ε) : ∀ᶠ i in l, ∃ Q, P i Q ε := by
    obtain ⟨B,small,sub⟩ := small_collar ok Ω (half_pos he)
    filter_upwards [near,t.eventually sub,pos t',
      t'.eventually (cover ok B _ (half_pos he))]
      with i near sub p ⟨R,h,_,cov⟩
    have hit : Covers C (collar C Ω (slow i)) (side i) R := fun x hx => cov x (sub hx)
    obtain ⟨Q,cover,le,mem⟩ := trim hit
    refine ⟨Q,⟨fun j => near (mem j),cover⟩,?_⟩
    have b : R.n * C.mass (side i) ≤ ε := by linarith [(abs_le.mp h).2]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le)
      (C.mass_pos p).le) b
  obtain ⟨Q,h⟩ := select t P (fun _ _ _ _ le h => ⟨h.1,h.2.trans le⟩)
    (fun _ => ⟨0,Fin.elim0⟩) approx
  refine ⟨Q,(h 1 zero_lt_one).mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [h _ (half_pos he), pos t'] with i hi p
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (C.mass_pos p).le)]
  exact hi.2.trans_lt (half_lt_self he)

end OAI.NumberTheory.Langlands.CubeChart.Tiling

namespace OAI.NumberTheory.Langlands.Plaque

open CubeChart.Tiling

/-- Net and tiling theorems. -/
public theorem tiling : Tiling where
  tiles ok := ⟨cover ok,pack ok,nets ok,boundary ok⟩
  density h ν := CubeChart.Tiling.density h ν

end OAI.NumberTheory.Langlands.Plaque

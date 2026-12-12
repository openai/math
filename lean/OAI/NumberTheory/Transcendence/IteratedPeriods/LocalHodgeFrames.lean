module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredFrameFamily
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiltrationProjectors
public import OAI.Analysis.Nash.Matrix
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-!
# IsLocalHodgeFrame adapted chart

A moving basis splitting F with fixed degree (-filtration index) labels,
analytic (indeed Nash after applying comparison). Choose suitable columns
of Nash projectors at the point by minimizing total degree. Use local
constancy of ranks. See `exists_localHodgeFrame`. Also `FrameRealizesFiltration` API such
as `shift_iff`, `arrow_iff`, `tensor`. Bits adapting `J.Projectors`
(`bounds_FdR`) and `J.Adapt` (`tens_mem_W`).
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Schanuel.Specialization Matrix Filter MatrixAnalytic OAI.Analysis.Nash MumfordTate.Spec
open scoped Topology Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]

lemma FrameRealizesFiltration.col {F : Frame n ℂ} {H} (h : FrameRealizesFiltration F H) (i : n) :
    F.mat.col i ∈ H (-(F.degree i : ℤ)) := by
  rw [h]
  intro j hj
  change (F.coor * F.mat) j i = 0
  rw [F.coor_mul_mat, one_apply_ne]
  rintro rfl; exact lt_irrefl _ hj

/-- Filtration displayed by a frame. -/
@[expose]
def frameFiltration (F : Frame n ℂ) (p : ℤ) : Submodule ℂ (n → ℂ) :=
  glSub F.basis {
    carrier := {x | ∀ i, -(F.degree i : ℤ) < p → x i = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' h g i hi := by simp [h i hi, g i hi]
    smul_mem' c _ h i hi := by simp [h i hi] }

lemma mem_frameFiltration (F : Frame n ℂ) (p : ℤ) (x) :
    x ∈ frameFiltration F p ↔ ∀ i, -(F.degree i : ℤ) < p → (F.coor *ᵥ x) i = 0 :=
  mem_glSub ..

lemma realizes_frameFiltration (F : Frame n ℂ) : FrameRealizesFiltration F (frameFiltration F) := mem_frameFiltration F

lemma FrameRealizesFiltration.eq_frameFiltration {F : Frame n ℂ} {H} (h : FrameRealizesFiltration F H) : H = frameFiltration F := by
  funext p
  exact Submodule.ext fun v => (h p v).trans (mem_frameFiltration ..).symm

lemma eq_sum_smul_columns (F : Frame n ℂ) (v) :
    v = ∑ i, (F.coor *ᵥ v) i • F.mat.col i := by
  calc
    _ = F.mat *ᵥ (F.coor *ᵥ v) := by rw [mulVec_mulVec, F.mat_mul_coor, one_mulVec]
    _ = _ := by
      funext j; rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm ..

lemma frameFiltration_le_of_cols (F : Frame n ℂ) (p) {S : Submodule ℂ (n → ℂ)}
    (cols : ∀ i, p ≤ -(F.degree i : ℤ) → F.mat.col i ∈ S) :
    frameFiltration F p ≤ S := by
  intro v hv
  rw [eq_sum_smul_columns F v]
  refine S.sum_mem fun i _ => ?_
  obtain hi | hi := le_or_gt p (-(F.degree i : ℤ))
  · exact S.smul_mem _ (cols i hi)
  rw [(mem_frameFiltration ..).mp hv i hi, zero_smul]
  exact S.zero_mem

lemma frameFiltration_antitone (F : Frame n ℂ) : Antitone (frameFiltration F) := by
  intro p q hpq v hv
  exact (mem_frameFiltration ..).mpr fun i hi => (mem_frameFiltration ..).mp hv i (hi.trans_le hpq)

lemma frameFiltration_le (F : Frame n ℂ) {H} (anti : Antitone H)
    (cols : ∀ i, F.mat.col i ∈ H (-(F.degree i : ℤ))) (p) :
    frameFiltration F p ≤ H p :=
  frameFiltration_le_of_cols F p fun i hi => anti hi (cols i)

lemma frameFiltration_finrank_eq {F G : Frame n ℂ} (h : F.degree = G.degree) (p) :
    Module.finrank ℂ (frameFiltration F p) = Module.finrank ℂ (frameFiltration G p) := by
  rcases F with ⟨d,_⟩
  rcases G with ⟨d',_⟩
  change d = d' at h
  subst d'
  rw [frameFiltration, frameFiltration, finrank_glSub, finrank_glSub]

lemma FrameRealizesFiltration.of_finrank_le {F G : Frame n ℂ} {H H' : ℤ → Submodule ℂ (n → ℂ)} (h : FrameRealizesFiltration F H)
    (d : G.degree = F.degree) (anti : Antitone H')
    (cols : ∀ i, G.mat.col i ∈ H' (-(G.degree i : ℤ)))
    (rank : ∀ i, Module.finrank ℂ (H' (1 - (G.degree i : ℤ))) ≤
      Module.finrank ℂ (H (1 - (G.degree i : ℤ)))) :
    FrameRealizesFiltration G H' := by
  have le := frameFiltration_le G anti cols
  intro p v
  refine ⟨fun hv i hi => ?_, fun hv => le p ((mem_frameFiltration ..).mpr hv)⟩
  have eq := Submodule.eq_of_le_of_finrank_le (le (1 - (G.degree i : ℤ)))
    ((rank i).trans (by rw [h.eq_frameFiltration, frameFiltration_finrank_eq d]))
  exact (mem_frameFiltration ..).mp (eq.ge (anti (show 1 - (G.degree i : ℤ) ≤ p by omega) hv)) i (by omega)

/-- A basis of columns of the projectors of minimum total degree realizes the filtration. -/
lemma exists_realizes_of_projectors {H : ℤ → Submodule ℂ (n → ℂ)} (anti : Antitone H)
    (top : ∃ l, H l = ⊤) (bot : H 1 = ⊥)
    (P : ℤ → Matrix n n ℂ) (proj : ∀ p, Projects (P p) (H p)) :
    ∃ F : Frame n ℂ, FrameRealizesFiltration F H ∧ ∃ indices : n → n,
      ∀ i, F.mat.col i = (P (-(F.degree i : ℤ))).col (indices i) := by
  classical
  let col (dk : ℕ × n) := (P (-(dk.1 : ℤ))).col dk.2
  let M (s : n → ℕ × n) := Matrix.of fun a i => col (s i) a
  let cost (s : n → ℕ × n) := ∑ i, (s i).1
  obtain ⟨s,u,min⟩ := (measure cost).wf.has_min {s | IsUnit (M s)} (by
    obtain ⟨l,h⟩ := top
    let d := (-l).toNat
    have : H (-(d : ℤ)) = ⊤ := top_unique (h ▸ anti (by dsimp [d]; omega))
    refine ⟨fun i => (d,i), ?_⟩
    change IsUnit (P (-(d : ℤ)))
    have e : P (-(d : ℤ)) = 1 := by
      ext a i
      have := (proj (-(d : ℤ))).fix (Pi.single i 1) (by simp [this])
      simpa [Pi.single_apply, Matrix.one_apply] using congrFun this a
    simp [e])
  replace u : IsUnit (M s) := u
  let F : Frame n ℂ := ⟨fun i => (s i).1, u.unit⟩
  refine ⟨F, ?_, fun i => (s i).2, fun _ => rfl⟩
  have le : ∀ p, frameFiltration F p ≤ H p := frameFiltration_le F anti (fun i => by
    have := (proj (-(F.degree i : ℤ))).mem (Pi.single (s i).2 1)
    change (P (-(F.degree i : ℤ))).col (s i).2 ∈ _
    simpa using this)
  intro p v
  refine ⟨fun hv i hi => ?_, fun hv => le p ((mem_frameFiltration ..).mpr hv)⟩
  by_cases h : 1 ≤ p
  · have := anti h hv
    rw [bot, Submodule.mem_bot] at this
    simp [this]
  let d := (-p).toNat
  have neg : -(d : ℤ) = p := by dsimp [d]; omega
  rw [← (proj p).fix _ hv, mulVec_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_left
  let t := Function.update s i (d,j)
  have less : cost t < cost s := by
    unfold cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun i => (s i).1) (Finset.mem_univ i)]
    apply add_lt_add_of_lt_of_le
    · simp [t]
      change d < F.degree i
      omega
    · exact le_of_eq (Finset.sum_congr rfl fun k hk =>
        by simp [t, (Finset.mem_erase.mp hk).1])
  have non : ¬ IsUnit (M t) := fun ht => min _ ht less
  have z : (M t).det = 0 := by simpa [isUnit_iff_isUnit_det] using non
  have upd : F.mat.updateCol i ((P p).col j) = M t := by
    ext a k
    by_cases hki : k = i
    · subst k
      simp [M, t, col, neg]
    · rw [updateCol_ne hki]
      simp [M, t, hki]
      rfl
  have cr := congrFun (det_smul_inv_mulVec_eq_cramer F.mat ((P p).col j)
    ((isUnit_iff_isUnit_det _).mp u)) i
  rw [cramer_apply, upd, z, Pi.smul_apply] at cr
  change (F.coor *ᵥ (P p).col j) i = 0
  have : F.coor = F.mat⁻¹ := GeneralLinearGroup.coe_inv _
  rw [this]
  exact (mul_eq_zero.mp cr).resolve_left ((isUnit_iff_isUnit_det _).mp u).ne_zero

variable {ι : Type} [Fintype ι] {U : Set (ι → ℂ)} {P : ComparisonFamily U n} {x : ι → ℂ}

lemma exists_deRhamFrame (h : P.IsAnalytic) (hx : x ∈ U) (bot : (P.fiber x).F id 1 = ⊥) :
    ∃ A : FilteredFrameFamily (ι → ℂ) n, NashAt x A.mat ∧
      ∀ᶠ y in 𝓝 x, FrameRealizesFiltration (A.frame y) ((P.fiber y).FdR id) := by
  classical
  obtain ⟨l, hl⟩ := (h.isMHS hx).opposed.topF
  choose M ha hp using h.filt hx
  obtain ⟨F,hF,j,hj⟩ := exists_realizes_of_projectors ((P.fiber x).anti_FdR id)
    ⟨l, by rw [RSys.FdR, hl, RSys.dRSub_eq_glSub, TopHomClass.map_top]⟩
    (by rw [RSys.FdR, bot, RSys.dRSub_eq_glSub, BotHomClass.map_bot])
    _ (fun p => (hp p).self_of_nhds)
  let L (y : ι → ℂ) := Matrix.of fun r i => M (-(F.degree i : ℤ)) y r (j i)
  have nash : NashAt x L := NashAt.matrix fun _ _ => (ha _).entries _ _
  have eq : L x = F.mat := Matrix.ext fun r i => congrFun (hj i).symm r
  have hxdet : IsUnit (L x).det := (isUnit_iff_isUnit_det _).mp (eq ▸ F.basis.isUnit)
  have ev := nash.det.analyticAt.continuousAt.eventually_ne hxdet.ne_zero
  let A : FilteredFrameFamily (ι → ℂ) n :=
    ⟨F.degree, fun y => if h : IsUnit (L y) then h.unit else 1⟩
  have near : L =ᶠ[𝓝 x] A.mat := by
    filter_upwards [ev] with y hy
    have hu : IsUnit (L y) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
    change L y = (if h : IsUnit (L y) then h.unit else 1).val
    rw [dite_eq_left hu]
    rfl
  refine ⟨A,nash.congr near, ?_⟩
  filter_upwards [near, eventually_all.mpr (fun i => hp (-(F.degree i : ℤ))),
    eventually_all.mpr (fun i => h.eventually_finrank_deRhamFiltration hx (1 - (F.degree i : ℤ)))]
    with y hy hcol hrank
  refine hF.of_finrank_le rfl ((P.fiber y).anti_FdR id) (fun i => ?_) (fun i => (hrank i).le)
  change (A.mat y).col i ∈ _
  rw [← hy]
  change (M (-(F.degree i : ℤ)) y).col (j i) ∈ (P.fiber y).FdR id (-(F.degree i : ℤ))
  simpa using (hcol i).mem (Pi.single (j i) 1)

/-- IsLocalHodgeFrame adapted chart; recording Nash in dR on the row side. -/
structure FilteredFrameFamily.IsLocalHodgeFrame (A : FilteredFrameFamily (ι → ℂ) n) (P : ComparisonFamily U n) (x : ι → ℂ) : Prop where
  analytic : AnalyticAt ℂ A.mat x
  nash : NashAt x (fun y => A.coor y * (P.comparisonMatrix y)⁻¹)
  realizes : ∀ᶠ y in 𝓝 x, FrameRealizesFiltration (A.frame y) ((P.fiber y).F id)

/-- Analyticity of the inverse frame. -/
lemma FilteredFrameFamily.analyticAt_coor {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : FilteredFrameFamily X n} {z : X} (h : AnalyticAt ℂ A.mat z) :
    AnalyticAt ℂ A.coor z := by
  change AnalyticAt ℂ (fun y => ((A.basis y)⁻¹).val) z
  simp only [GeneralLinearGroup.coe_inv]
  exact h.matrix_inv (A.basis z).isUnit

theorem exists_localHodgeFrame (h : P.IsAnalytic) (hx : x ∈ U) (bot : (P.fiber x).F id 1 = ⊥) :
    ∃ A : FilteredFrameFamily (ι → ℂ) n, A.IsLocalHodgeFrame P x := by
  obtain ⟨L,hn,hr⟩ := exists_deRhamFrame h hx bot
  let A : FilteredFrameFamily (ι → ℂ) n := ⟨L.degree, fun y => (P.comparison y)⁻¹ * L.basis y⟩
  have co (y) : A.coor y = L.coor y * P.comparisonMatrix y := by
    change (((P.comparison y)⁻¹ * L.basis y)⁻¹).val = _
    rw [_root_.mul_inv_rev, inv_inv]
    rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · change AnalyticAt ℂ (fun y => ((P.comparison y)⁻¹).val * L.mat y) x
    simp only [GeneralLinearGroup.coe_inv]
    exact ((h.analytic hx).matrix_inv (P.comparison x).isUnit).matrix_mul hn.analyticAt
  · refine (hn.matrix_inv ((isUnit_iff_isUnit_det _).mp (L.basis x).isUnit)).congr
      (Eventually.of_forall fun y => ?_)
    change (L.mat y)⁻¹ = A.coor y * (P.comparisonMatrix y)⁻¹
    rw [co, Matrix.mul_assoc, mul_nonsing_inv (P.comparisonMatrix y)
      ((isUnit_iff_isUnit_det _).mp (P.comparison y).isUnit), Matrix.mul_one]
    exact (GeneralLinearGroup.coe_inv _).symm
  · filter_upwards [hr] with y hy p v
    have e : v ∈ (P.fiber y).F id p ↔ P.comparisonMatrix y *ᵥ v ∈ (P.fiber y).FdR id p := by
      rw [RSys.FdR, RSys.dRSub_eq_glSub]
      exact (gl_mem_glSub ..).symm
    rw [e, hy]
    change _ ↔ ∀ i, -(L.degree i : ℤ) < p → (A.coor y *ᵥ v) i = 0
    rw [co, ← mulVec_mulVec]
    rfl

/-! ## Filtration interpretation of frame arrows -/

namespace FrameRealizesFiltration

variable {m : Type} [DecidableEq m] [Fintype m]
  {F : Frame n ℂ} {G : Frame m ℂ}
  {H : ℤ → Submodule ℂ (n → ℂ)} {K : ℤ → Submodule ℂ (m → ℂ)}
  (f : FrameRealizesFiltration F H) (g : FrameRealizesFiltration G K)

include f in
lemma span {p} {S : Submodule ℂ (n → ℂ)}
    (cols : ∀ i, p ≤ -(F.degree i : ℤ) → F.mat.col i ∈ S) :
    H p ≤ S := by rw [f.eq_frameFiltration]; exact frameFiltration_le_of_cols F p cols

include f in
lemma anti : Antitone H := by rw [f.eq_frameFiltration]; exact frameFiltration_antitone F

include f g

lemma shift_iff (M : Matrix m n ℂ) (a) :
    ShiftGE (fun i => -(G.degree i : ℤ)) (fun i => -(F.degree i : ℤ)) a (F.Twist G M) ↔
      ∀ p v, v ∈ H p → M *ᵥ v ∈ K (p+a) := by
  constructor
  · intro h p v hv
    refine f.span (S := (K (p+a)).comap (M.mulVecLin)) (fun j hj => ?_) hv
    change M *ᵥ F.mat.col j ∈ K (p+a)
    rw [g]
    intro i hi
    rw [mulVec_mulVec]
    exact @h i j (by dsimp only; omega)
  · intro h i j hj
    dsimp only at hj
    have := (g _ _).mp (h _ _ (f.col j)) i (by omega)
    rw [mulVec_mulVec] at this
    exact this

lemma arrow_iff (M : Matrix m n ℂ) :
    F.Arrow G M ↔ ∀ p v, v ∈ H p → M *ᵥ v ∈ K p := by
  simpa only [add_zero] using f.shift_iff g M 0


lemma tensor :
    FrameRealizesFiltration (n := n × m)
      ⟨fun ij => F.degree ij.1 + G.degree ij.2, glTens (F.basis,G.basis)⟩
      (convSub vecTensor H K) := by
  let L : Frame (n × m) ℂ :=
    ⟨fun ij => F.degree ij.1 + G.degree ij.2, glTens (F.basis,G.basis)⟩
  suffices convSub vecTensor H K = frameFiltration L from this.symm ▸ realizes_frameFiltration L
  funext p
  apply le_antisymm
  · refine convSub_le fun a b e => Submodule.map₂_le.mpr fun x hx y hy =>
      (mem_frameFiltration ..).mpr ?_
    rintro ⟨i,j⟩ hij
    change (((glTens _)⁻¹).val *ᵥ vecTensor x y) (i,j) = 0
    rw [← map_inv, glTens_val, kronecker_mulVec_vecTensor]
    change (F.coor *ᵥ x) i * (G.coor *ᵥ y) j = 0
    change -(↑(F.degree i + G.degree j) : ℤ) < p at hij
    by_cases hi : -(F.degree i : ℤ) < a
    · rw [(f _ _).mp hx i hi, zero_mul]
    · rw [(g _ _).mp hy j (by omega), mul_zero]
  · apply frameFiltration_le_of_cols
    rintro ⟨i,j⟩ hij
    change p ≤ -(↑(F.degree i + G.degree j) : ℤ) at hij
    have hy : G.mat.col j ∈ K (p + F.degree i) :=
      g.anti (by omega) (g.col j)
    have h := apply_mem_convSub vecTensor (f.col i) hy
    rw [add_comm p, neg_add_cancel_left] at h
    exact h

end FrameRealizesFiltration

end OAI.NumberTheory.Transcendence.IteratedPeriods

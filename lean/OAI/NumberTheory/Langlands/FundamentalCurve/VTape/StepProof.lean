module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.StepZoom

/-! Endpoints of a manifest. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical
variable [Fintype ι] {i : ι} {A B : ι → LProfile G} {F F' : LProfile G}
variable {u δ : ℝ} {b : Batch ℝ}

def probeNet (i : ι) (A : ι → LProfile G) (u : ℝ) (F : LProfile G) :=
  u - F.mass - side i A

def column (p : TimeMode G) (i : ι) (A : ι → LProfile G) (F : LProfile G) (j : ι) :=
  (starColumn i A F j).coord p

def offset (i : ι) (A : ι → LProfile G) (F : LProfile G) :=
  (A i).mass - F.moment

def credit (t : VTape R G) (p : TimeMode G) (i : ι) (A : ι → LProfile G) (u : ℝ) (F : LProfile G) :=
  t.balance p i A u F + probeNet i A u F • offset i A F • dir p.dim i

section
omit [T2Space G] [SecondCountableTopology G]
variable {n : ℕ}

private lemma theta_prod (x : Mat n) : theta (star x * x) = ‖x‖ ^ 2 / n := by
  rw [theta, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  rw [sum_comm]
  simp

private lemma side_extend [Fintype κ] :
    side (.inl i) (extend κ A) = side i A := by
  simp [side,extend,Fintype.sum_sum_type]

private lemma side_nonneg : 0 ≤ side i A :=
  sum_nonneg (fun j _ => (A j).moment_nonneg)

omit [Fintype ι] in
private lemma column_extend (p : TimeMode G) :
    column p (.inl i) (extend κ A) F = extend κ (column p i A F) := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = i <;> simp [column,starColumn,extend,h]
  | inr j => simp [column,starColumn,extend]

end

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

private lemma credit_eq (hf : W F) (hu : F.mass < u) :
    t.credit p i A u F =
      (fun j => if j = i then
        (u-side i A) * (A i).mass + a * theta (star (F.coord p) * F.coord p)
        else 0,
       fun j => (A j).coord p * F.coord p) := by
  rw [credit,balance,h.d_kernel hf hu,EReal.toReal_coe, neg_div,
    mul_div_cancel_left₀ _ h.mult_pos.ne']
  have e : deposit p i A F =
      (fun j => if j = i then F.mass * (A i).mass - F.moment * side i A else 0,
       fun j => (A j).coord p * F.coord p) := rfl
  apply Prod.ext
  · funext j
    simp only [e,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      dir,probeNet,offset,smul_eq_mul,theta_prod]
    split_ifs <;> ring
  · simp [e,dir]

private lemma credit_herm (hf : W F) (hu : F.mass < u) :
    Herm p.alg (border a i (t.credit p i A u F)) := by
  rw [h.credit_eq hf hu]
  exact herm_border _ _ fun j => p.alg.mul_mem ((A j).coord_mem _) (F.coord_mem _)

private lemma credit_same (hf : W F) (hf' : W F')
    (hu : F.mass < u) (hu' : F'.mass < u) :
    Same (border a i (t.credit p i A u F' - t.credit p i A u F))
      (sqr (column p i A F') - sqr (column p i A F)) := by
  rw [h.credit_eq hf' hu', h.credit_eq hf hu]
  constructor
  · intro j
    apply mul_left_cancel₀ h.pos.ne'
    rw [border_apply,ite_eq_left rfl,width_diag p.dim_pos h.pos.ne']
    by_cases hj : j = i
    · simp [hj,sqr,column,starColumn,mul_sub]
    · simp [hj,sqr,column,starColumn]
  · intro j l hjl
    rw [border_apply, ite_eq_right hjl]
    by_cases hl : l = i
    · subst l
      simp [sqr,column,starColumn,hjl]
    · by_cases hj : j = i <;> simp [hj,hl,sqr,column,starColumn]

variable [ChargeTensorAPI]

private lemma score_end {D : Sq p.dim ι} (hp : Presents p W univ P D)
    (ha : ∀ j, W (A j)) (hf : W F) :
    t.score (width a D) u P i A F =
      h.V.v (augment a (D + border a i (offset i A F • dir p.dim i))
        (column p i A F) (probeNet i A u F)) := by
  have hs : ∀ j, W (starColumn i A F j) := by
    intro j
    by_cases hj : j = i
    · rw [starColumn,hj, Function.update_self]; exact h.rev hf
    · rw [starColumn,Function.update_of_ne hj]
      exact ha j
  rw [h.V_probe (x := column p i A F) (hp.of_off ?_) hs (fun _ => rfl)]
  · apply rank_eq_vol
    rintro (j|⟨⟩) _
    · rw [Sum.elim_inl,Sum.elim_inl,h.width_border]
      by_cases hj : j = i <;>
        simp [plus,dir,cost,offset,Fintype.sum_sum_type,probe,starColumn,hj] <;> ring
    · simp only [Sum.elim_inr,cost,Fintype.sum_sum_type,probe,probeNet]
      rw [← add_sum_erase _ (fun j => (starColumn i A F j).moment) (mem_univ i)]
      have e : ∑ j ∈ univ.erase i, (starColumn i A F j).moment = side i A :=
        sum_congr rfl fun j hj => by rw [starColumn,Function.update_of_ne (mem_erase.mp hj).1]
      rw [e]
      simp [starColumn]
  · intro j _ l _ hjl
    simp [border_apply,dir,hjl]

private lemma score_end' [Fintype κ] {D : Sq p.dim (ι ⊕ κ)}
    {P : ι ⊕ κ → ι ⊕ κ → LProfile G} (hp : Presents p W univ P D)
    (ha : ∀ j, W (A j)) (hf : W F) :
    t.score (width a D) u P (.inl i) (extend κ A) F =
      h.V.v (augment a (D + block κ (border a i (offset i A F • dir p.dim i)))
        (extend κ (column p i A F)) (probeNet i A u F)) := by
  have ha' : ∀ j, W (extend κ A j)
    | .inl j => ha j
    | .inr _ => h.zero
  rw [h.score_end hp ha' hf,column_extend, probeNet,side_extend, ← border_extend]
  rw [show offset (.inl i) (extend κ A) F • dir p.dim (.inl i) =
    (extend κ (offset i A F • dir p.dim i).1, extend κ (offset i A F • dir p.dim i).2) by
      apply Prod.ext <;> funext j <;> cases j <;> simp [offset,dir,extend]]
  rfl

variable {ε r : ℝ} {β : Batch (Border p.dim ι)}

omit [ChargeTensorAPI] in
private lemma mean_end (hf : W F) (hf' : W F')
    (hu : F.mass < u) (hu' : F'.mass < u)
    (ho : offset i A F = 0)
    (hm : Manifest h i A δ ε u F F' β)
    (he : ‖(border a i (n := p.dim))‖ * ε ≤ r) :
    ∃ E, Herm p.alg E ∧ ‖E‖ ≤ r ∧
      Same (probeNet i A u F' • border a i (offset i A F' • dir p.dim i) +
        ∑ j, β.w j • border a i (β.val j)) (sqr (column p i A F') - sqr (column p i A F) + E) := by
  let B := border a i (n := p.dim)
  let E := B ((∑ j, β.w j • β.val j) -
    (t.balance p i A u F' - t.balance p i A u F))
  let D := B (t.credit p i A u F' - t.credit p i A u F)
  have hd : Herm p.alg D := by
    rw [show D = _ from map_sub B _ _]
    exact (h.credit_herm hf' hu').sub (h.credit_herm hf hu)
  have hs : D + E = probeNet i A u F' • B (offset i A F' • dir p.dim i) +
      ∑ j, β.w j • B (β.val j) := by
    unfold D E
    rw [credit,credit,ho,zero_smul,smul_zero,add_zero]
    simp only [map_add,map_sub,map_smul,map_sum]
    abel
  refine ⟨E, ?_, (B.le_opNorm_of_le hm.mean).trans he, ?_⟩
  · rw [← add_sub_cancel_left D E, hs]
    exact ((Herm.smul (herm_border _ _ (by simp [dir])) _).add
      (herm_sum _ _ (fun j _ => (hm.herm j).smul _))).sub hd
  · rw [← hs]
    have hsame : Same D _ := h.credit_same hf hf' hu hu'
    constructor
    · intro j
      rw [Matrix.add_apply,Matrix.add_apply,theta_add,theta_add,hsame.1]
    · intro j l hj
      rw [Matrix.add_apply,Matrix.add_apply,hsame.2 j l hj]

private lemma column_step (ha : ∀ j, W (A j)) (hf : W F) (hf' : W F') (hle : F ≤ F')
    (ho : offset i A F = 0) (hr : 0 < r) :
    Nonempty (Step p.alg a h.V (column p i A F) (column p i A F') r) := by
  have hm := LProfile.mass_mono hle
  obtain ⟨δ,hd,hd'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (F'.mass-F.mass) * Real.exp 2 ≤ r := by
    have ht : Tendsto (fun δ => δ * (F'.mass-F.mass) * Real.exp 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto id (𝓝[>] (0:ℝ)) _).mul_const (F'.mass-F.mass)).mul_const (Real.exp 2)
    exact (Eventually.and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin) (ht.eventually (ge_mem_nhds hr))).exists
  let c := ‖border a i (n := p.dim)‖
  have hc := show 0 ≤ c from norm_nonneg _
  let ε := r / (c + 1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : c * ε ≤ r :=
    (mul_le_mul_of_nonneg_right (show c ≤ c+1 by linarith) he.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have ht := h.trail (i := i) ha (h.tall hf) (h.tall hf') hle hd he
  obtain ⟨u,hu,β,hb⟩ := ((eventually_gt_atTop (F'.mass + side i A)).and ht).exists
  have hu' : F'.mass < u := (le_add_of_nonneg_right side_nonneg).trans_lt hu
  have mean := h.mean_end hf hf' (hm.trans_lt hu') hu' ho hb he'
  refine h.step_of_zoom (A := A) (i := i)
    (τ := probeNet i A u F)
    (fun _ => LProfile.coord_mem _ _) (fun _ => LProfile.coord_mem _ _)
    hb.nonneg ?_ hb.herm ?_ ?_ ?_ mean (q := δ*β.mass) ?_ ?_ ?_
  · exact herm_border _ _ (by simp [dir])
  · unfold probeNet; linarith
  · unfold probeNet; linarith
  · rw [← Batch.mass,hb.mass,probeNet,probeNet]
    ring
  · rw [hb.mass]
    exact mul_nonneg hd.le (sub_nonneg.mpr hm)
  · rwa [hb.mass]
  · intro κ _ D hD hk
    obtain ⟨P,hp⟩ := h.present (S := univ) hD
    have e := hb.bound hp hk
    rw [h.score_end' hp ha hf,h.score_end' hp ha hf',ho,zero_smul,map_zero] at e
    have hz : block κ (0 : Sq p.dim ι) = 0 := by
      ext (_|_) (_|_) : 2 <;> simp [block,MatrixVolume.attach]
    rwa [hz,add_zero,sub_le_iff_le_add', ← add_assoc] at e

/-- Finite step law for arbitrary probe columns differing in one row. -/
theorem step (i : ι) (x y : ι → Mat p.dim)
    (hx : ∀ j, x j ∈ p.alg) (hy : ∀ j, y j ∈ p.alg)
    (same : ∀ j ≠ i, x j = y j) (r : ℝ) (hr : 0 < r) :
    Nonempty (Step p.alg a h.V x y r) := by
  choose A ha hc using fun j => h.onto (hx j)
  let F := (A i).rev
  have hf : W F := h.rev (ha _)
  obtain ⟨H,hH,hc'⟩ := h.onto (p.alg.sub_mem (hy i) (hx i))
  have ex : column p i A F = x := by
    funext j
    by_cases hj : j = i <;> simp [column,starColumn,F,hj,hc]
  have ey : column p i A (F + H.rev) = y := by
    funext j
    by_cases hj : j = i
    · simp [column,starColumn,F,hj,hc,hc']
    · rw [column,starColumn,Function.update_of_ne hj,hc,same _ hj]
  rw [← ex, ← ey]
  exact h.column_step ha hf (h.add hf (h.rev hH))
    (fun _ => le_add_of_nonneg_right (H.rev.nonneg _)) (by simp [offset,F]) hr

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model

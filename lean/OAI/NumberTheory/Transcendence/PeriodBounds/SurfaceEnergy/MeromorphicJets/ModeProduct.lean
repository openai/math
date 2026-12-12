module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.PoleBounds

/-!
# Product law for the interval of modes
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

lemma Raw.below (r : Raw ι m n) : mode r < m := by
  cases r <;> simp only [mode,Sum.elim_inl,Sum.elim_inr] <;> omega

def Seed.cargo (s : Seed S ι) (P : ι → Port S) (m n : ℕ)
    {α : Type} (F : α → S → ℂ) : Matrix (Raw ι m n) α ℂ :=
  .of fun r k => s.C P (dock r) (mode r) (F k)

def imprint [DecidableEq ι] (P : ι → Port S) (a : S → ℂ) (m n l k : ℕ) :
    Matrix (Raw ι m n) (Raw ι l k) ℂ :=
  .of fun r b => if dock b = dock r then
    portCoef (P (dock r)) (mode r - mode b) a else 0

variable {q l k : ℕ} {C : ℝ} {a : S → ℂ}
variable {α : Type} {F : α → S → ℂ}

lemma stamp_cost [DecidableEq ι] (ha : Seal t P x p q C a) :
    MatSmall (C*p) (imprint P a m n l k) := by
  intro r b
  simp only [imprint,Matrix.of_apply]
  split
  · exact ha.bill ..
  · rw [norm_zero]; positivity

lemma dock_inj : InjOn (@mode ι m n) {r | dock r = i} := by
  rintro (⟨i',j⟩|⟨i',j⟩) (h₁ : i' = i) (⟨i'',j'⟩|⟨i'',j'⟩) (h₂ : i'' = i)
  all_goals
    simp only [mode,Sum.elim_inl,Sum.elim_inr,h₁,h₂,
      Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and]
    omega

lemma dock_cover : SurjOn (@mode ι m n) {r | dock r = i} (Ico (-n) m) := by
  rintro k ⟨hl,hu⟩
  obtain h|h := lt_or_ge k 0
  · exact ⟨.inl (i,⟨(-k-1).toNat,by omega⟩),rfl,by simp [mode]; omega⟩
  · exact ⟨.inr (i,⟨k.toNat,by omega⟩),rfl,Int.toNat_of_nonneg h⟩

lemma Glass.convolve {β : Type*} {w u v J : ℤ}
    (ht : Glass L t x)
    (ha : (bare S).Low a x u) (hf : L.Low f x v)
    {d : Finset β} {b : β → ℤ} (inj : InjOn b d) (cover : SurjOn b d (Ico v w))
    (hJ : J < u + w) :
    t.C x J (a*f) =
      ∑ i ∈ d, cf t.height x 1 (J-b i) a * t.C x (b i) f := by
  have := (ha.mul (ht.truncate hf inj cover)).zero ht.focus ht.frame hJ
  rw [mul_sub,map_sub,sub_eq_zero,Finset.mul_sum,map_sum] at this
  rw [this]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, Scope.beam, beam_shift ht.focus ht.frame ha.mero,
    smul_eq_mul, mul_comm]

variable [Fintype ι] [DecidableEq ι]

namespace Sound

variable (H : Sound s P)
include H

lemma imprint_cargo
    (ha : ∀ i, (bare S).Low a (P i).center (-q))
    (hf : ∀ j i, s.line.Low (F j) (P i).center (-k)) (h : m+q ≤ l) :
    imprint P a m n l k * s.cargo P l k F =
      s.cargo P m n (fun j => a * F j) := by
  ext r j
  simp only [Matrix.mul_apply, imprint, Seed.cargo, Matrix.of_apply,
    ite_mul, zero_mul, ← Finset.sum_filter]
  have ht : Glass s.line (s.look P (dock r)) (P (dock r)).center :=
    ⟨H.chart _,H.frame _⟩
  let d := Finset.univ.filter fun b : Raw ι l k => dock b = dock r
  have ed : (d : Set (Raw ι l k)) = {b | dock b = dock r} := by simp [d]
  refine (Finset.sum_congr (s₂ := d) rfl ?_).trans (ht.convolve
    (ha _) (hf j _) (w := l) (b := mode) (by rw [ed]; exact dock_inj)
    (by rw [ed]; exact dock_cover) (by have := r.below; omega)).symm
  intro b hb
  rw [(Finset.mem_filter.mp hb).2]
  rfl

variable [CompactSpace S]

omit [Fintype ι] [DecidableEq ι] in
lemma column_low (j : ι × Fin n) : PoleBounds s.line P n (s.sectionFn P j.1 j.2) := by
  refine ⟨fun i => ?_, fun _ h => (H.regular _ _ (h _)).safe⟩
  obtain rfl|hne := eq_or_ne i j.1
  · exact (H.lowPt _ _).mono (by omega)
  · exact (H.regular _ _ ((center_inj H.legal).ne hne)).safe.mono (by omega)

omit [DecidableEq ι] in
lemma mix_low (v : ι × Fin n → ℂ) : PoleBounds s.line P n (s.mix P v) :=
  ⟨fun i => low_sum (fun j _ => ((H.column_low j).port i).smul _),
    fun x hx => low_sum (fun j _ => ((H.column_low j).away x hx).smul _)⟩

omit [Fintype ι] in
lemma column_neg (i j : ι × Fin n) :
    s.C P i.1 (-i.2.val-1) (s.sectionFn P j.1 j.2) =
      (1 : Matrix (ι × Fin n) (ι × Fin n) ℂ) i j := by
  rw [H.cf_neg _ _ _ (by omega), Matrix.one_apply]
  exact if_congr (by simp [Prod.ext_iff,Fin.ext_iff]) rfl rfl

omit [Fintype ι] in
lemma cargo_graph :
    s.cargo P m n (fun j : ι × Fin n => s.sectionFn P j.1 j.2) =
      s.graph P m n := by
  ext (i|i) j
  · exact H.column_neg ..
  · exact H.cf_pos ..

omit [DecidableEq ι] in
lemma mix_neg (v : ι × Fin n → ℂ) (i : ι × Fin n) :
    s.C P i.1 (-i.2.val-1) (s.mix P v) = v i := by
  classical
  simp [Seed.mix,H.column_neg,Matrix.one_apply]

omit [DecidableEq ι] in
lemma via_mix (hf : PoleBounds s.line P n f) (v : ι × Fin n → ℂ)
    (hv : ∀ i, s.C P i.1 (-i.2.val-1) f = v i) (x : S) :
    f =ᶠ[𝓝[≠] x] s.mix P v := by
  let g := f - s.mix P v
  have hm := H.mix_low v
  have safe (x : S) : s.line.Safe g x := by
    by_cases hx : ∀ i, x ≠ (P i).center
    · exact (hf.away _ hx).sub (hm.away _ hx)
    push Not at hx
    obtain ⟨i,rfl⟩ := hx
    have low : s.line.Low g _ _ := (hf.port i).sub (hm.port i)
    refine (low.mero.low_iff (H.chart i) (H.frame i)).mpr ?_
    intro J hJ
    by_cases h : J < -n
    · exact low.zero (H.chart i) (H.frame i) h
    let b : ι × Fin n := (i,⟨(-J-1).toNat,by omega⟩)
    rw [show J = -(b.2.val:ℤ)-1 by simp only [b]; omega]
    exact (map_sub _ _ _).trans
      (sub_eq_zero.mpr ((hv b).trans (H.mix_neg v b).symm))
  have hmend := H.good.acyclic.h0 _ (fun y => (safe y).mend)
  have he := (safe x).mero.mend_eq.symm
  rw [hmend] at he
  exact he.mono fun _ hy => sub_eq_zero.mp hy

lemma extra_cargo (ht : t.Ready s P) (hx : x ∈ wet P)
    (hf : ∀ j, PoleBounds s.line P n (F j))
    {A : Matrix (Fin p) α ℂ} (hA : ∀ i j, t.C x i.val (F j) = A i j) :
    s.extra P t p m n x * s.cargo P m n F = Matrix.fromRows 0 A := by
  let D := (s.cargo P m n F).submatrix Sum.inl id
  let U := (s.cargo P m n F).submatrix Sum.inr id
  have hm (j) := H.via_mix (hf j) (fun i => D i j) (fun i => rfl)
  have hu : U = s.mat P m n * D := by
    ext i j
    change s.C P i.1 i.2.val (F j) = _
    rw [cf_congr (H.chart _) (hm j _),Seed.mix,map_sum,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,H.cf_pos,smul_eq_mul,mul_comm]; rfl
  have ha : A = s.jets P t p n x * D := by
    ext i j
    rw [← hA,cf_congr (ht.coord _ hx) (hm j _),Seed.mix,map_sum,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,H.cf_jet ht hx,smul_eq_mul,mul_comm]; rfl
  rw [show s.cargo P m n F = Matrix.fromRows D U by ext (i|i) j <;> rfl,
    Seed.extra,Matrix.fromRows_mul, Seed.obst,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.one_mul, Matrix.neg_mul, hu, neg_add_cancel,
    Matrix.zero_mul, add_zero, ha]

end Sound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

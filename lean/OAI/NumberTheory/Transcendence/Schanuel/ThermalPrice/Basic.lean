module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator

/-! Use of thermal kernel inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {X Y : Type}

/-- The incidence matrix for a function (for pullback). -/
def policy (K : Type) [Zero K] [One K] [DecidableEq Y] (f : X → Y) : Matrix X Y K :=
  Matrix.of fun i j => if f i = j then 1 else 0

section
variable [DecidableEq Y] {K : Type} [CommSemiring K]

lemma policy_pure [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y} {f : X → Y}
    (hl : LX.Local LY f) :
    (LX.prod LY).Pure (vec (policy K f)) :=
  Layout.pure_eq (hl.comp (by apply Layout.local_fst)) (by apply Layout.local_snd)

lemma policy_transpose_pure [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y} {f : X → Y}
    (hl : LX.Local LY f) :
    (LY.prod LX).Pure (vec (policy K f)ᵀ) :=
  Layout.pure_eq (hl.comp (by apply Layout.local_snd)) (by apply Layout.local_fst)

lemma policy_apply [Fintype Y] (f : X → Y) (y : Y → K) :
    policy K f *ᵥ y = y ∘ f := by
  ext; simp [policy, Matrix.mulVec, dotProduct]

lemma Op.policy [Fintype X] [Fintype Y] {f : X → Y} (hf : Function.Injective f) :
    Op (policy ℂ f) 1 :=
  ⟨zero_le_one, fun x => by rw [policy_apply, one_mul]; exact eu_comp_le x hf⟩

lemma policy_transpose_apply [Fintype X] {f : X → Y} (hf : Function.Injective f)
    (y : Y → K) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    (policy K f)ᵀ *ᵥ (y ∘ f) = y := by
  ext j
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    simp [Matrix.mulVec, dotProduct, policy, hf.eq_iff]
  · have h' : ∀ i, f i ≠ j := fun i he => h ⟨i,he⟩
    simp [Matrix.mulVec, dotProduct, policy, h', hy j h]

end

namespace Thermal
variable {t : ℝ} (P : Thermal t) [Nonempty X] [Nonempty Y]

lemma pure_kernel [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {b : ℝ}
    (h : (LX.prod LY).Pure (vec M)) (hop : Op M b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y := by
  simpa using P.kernel h.tp hop y

lemma pure_mono [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ}
    (h : (LX.prod LY).Pure (vec M)) (hop : Op M 1) (y) :
    P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by
  simpa using P.pure_kernel h hop y

section
variable [Finite X] [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y}

lemma pull_le {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  rw [← policy_apply]
  exact P.pure_mono (policy_pure hl) (Op.policy hf) y

lemma pull_eq {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y : Y → ℂ)
    (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  apply le_antisymm (P.pull_le hl hf y)
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_mono (policy_transpose_pure hl) (Op.policy hf).transpose _

lemma equiv {e : X ≃ Y} (hl : LX.Local LY e) (y) :
    P.ρ LX (y ∘ e) = P.ρ LY y :=
  P.pull_eq hl e.injective y (fun j h => (h (e.surjective j)).elim)

lemma comap (L : Layout Plane Y) (e : X ≃ Y) (y) :
    P.ρ (L.comap e) (y ∘ e) = P.ρ L y :=
  P.equiv (L.local_comap e) y

@[simp] lemma pow (L : Layout Plane X) (x) (n : ℕ) :
    P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  simp [Layout.pow, tpow, P.prod]

-- As Profile.mul
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    P.ρ (L.prod M) (tmul T U) = P.ρ L T * P.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let a (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun b => (b true, b false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have he : (Layout.pi l).Local (L.prod M) e := fun _ _ _ h => ⟨h true, h false⟩
  have ta : tpi a = tmul T U ∘ e := by ext; rw [tpi_apply, Fintype.prod_bool]; rfl
  rw [← P.equiv he, ← ta, P.prod, Fintype.prod_bool]

end

lemma unit (L : Layout Plane Unit) : P.ρ L 1 = 1 := by
  let e : (Fin 0 → Unit) ≃ Unit :=
    ⟨fun _ => (), fun _ _ => (), fun _ => Subsingleton.elim .., fun _ => rfl⟩
  have he : (L.pow 0).Local L e := fun s _ _ _ => L.refl s ()
  rw [← P.equiv he, show (1 : Unit → ℂ) ∘ e = tpow 1 0 by ext; simp [tpow], P.pow, pow_zero]

lemma const (L : Layout Plane Unit) (c : ℂ) : P.ρ L (fun _ => c) = ‖c‖ ^ t := by
  rw [show (fun _ => c) = c • (1 : Unit → ℂ) by ext; simp, P.smul, P.unit, mul_one]

lemma lower [Finite X] (L : Layout Plane X) (x) (i : X) : ‖x i‖ ^ t ≤ P.ρ L x := by
  rw [← P.const (Layout.atom 0 _)]
  exact P.pull_le ((Layout.atom 0 Unit).local_const L i) (fun _ _ _ => rfl) x

lemma upper [Fintype X] {L : Layout Plane X} {x} {a : ℝ} (h : TP L x a) :
    P.ρ L x ≤ 2 ^ a * eu x ^ t := by
  let M : Matrix X Unit ℂ := Matrix.of fun i _ => x i
  let Y := Layout.atom (0 : Plane) Unit
  have k : TP (L.prod Y) (vec M) a := h.pull (L.local_fst Y)
  simpa only [show M *ᵥ 1 = x by ext; simp [Matrix.mulVec, dotProduct, M], P.unit, mul_one]
    using P.kernel k (Op.col _) 1

open scoped ComplexConjugate

lemma pure [Fintype X] {L : Layout Plane X} {x} (hx : L.Pure x) :
    P.ρ L x = eu x ^ t := by
  by_cases h : x = 0
  · simp [h, P.zero, Real.zero_rpow P.tpos.ne']
  apply le_antisymm
  · simpa using P.upper hx.tp
  let M : Matrix Unit X ℂ := Matrix.of fun _ i => conj (x i)
  let Y := Layout.atom (0 : Plane) Unit
  have k : (Y.prod L).Pure (vec M) := (hx.hom conj).pull (Y.local_snd L)
  have hm : Op M (eu x) := (Op.col x (Y := Unit)).conjTranspose
  have c : M *ᵥ x = fun _ => ((eu x ^ 2 : ℝ) : ℂ) := by
    ext; rw [eu_sq]
    simp [Matrix.mulVec, dotProduct, M, Complex.conj_mul']
  have h' := P.pure_kernel k hm x
  rw [c, P.const, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq,
      Real.mul_rpow (eu_nonneg _) (eu_nonneg _)] at h'
  exact le_of_mul_le_mul_left h' (Real.rpow_pos_of_pos (eu_pos h) _)

lemma single [Finite X] [DecidableEq X] (L : Layout Plane X) (i : X) (c : ℂ) :
    P.ρ L (Pi.single i c) = ‖c‖ ^ t := by
  rw [← P.pull_eq ((Layout.atom 0 Unit).local_const L i) (fun _ _ _ => rfl)]
  · simpa [Function.comp_def] using P.const (Layout.atom 0 Unit) c
  · simp +contextual

section
variable [Finite X] (L : Layout Plane X)

lemma neg (x) : P.ρ L (-x) = P.ρ L x := by simpa using P.smul L x (-1)

lemma add {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (x y) :
    P.ρ L (x+y) ^ (width s + t)⁻¹ ≤
      P.ρ L x ^ (width s + t)⁻¹ + P.ρ L y ^ (width s + t)⁻¹ := by
  simpa [Fintype.sum_bool] using P.sum hs hL (fun b => cond b x y)

lemma dist_le {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (x y) :
    dist (P.ρ L x ^ (width s + t)⁻¹) (P.ρ L y ^ (width s + t)⁻¹) ≤
      P.ρ L (x-y) ^ (width s + t)⁻¹ := by
  have a := P.add L hs hL (x-y) y
  have b := P.add L hs hL (-(x-y)) x
  rw [P.neg, neg_sub] at b
  rw [sub_add_cancel] at a b
  rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma log_pow (x) (n : ℕ) : P.log (L.pow n) (tpow x n) = n * P.log L x := by
  simp [log, Real.log_pow]

lemma log_mul [Finite Y] (LY : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod LY) (tmul x y) = P.log L x + P.log LY y := by
  unfold log; rw [P.mul, Real.log_mul (P.pos L hx).ne' (P.pos LY hy).ne']

lemma log_smul {c : ℂ} {x} (hc : c ≠ 0) (hx : x ≠ 0) :
    P.log L (c • x) = t * Real.log ‖c‖ + P.log L x := by
  have hc' := norm_pos_iff.mpr hc
  unfold log
  rw [P.smul, Real.log_mul (Real.rpow_pos_of_pos hc' t).ne' (P.pos L hx).ne', Real.log_rpow hc']

end

lemma log_prod {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) {x} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [P.prod, Real.log_prod (by exact fun i _ => (P.pos _ (hx i)).ne')]

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

import OAI.RepresentationTheory.Algebraic.PeterWeyl

/-!
Laurent coefficients split rational representations of the multiplicative group into weight spaces.
-/

/-! Algebraic extraction of Laurent coefficients. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem zpow_distinct {n m : ℤ} (h : ∀ z : ℂˣ, (z : ℂ)^n = (z : ℂ)^m) :
    n = m := by
  have h2 : (2 : ℂ)^n = (2 : ℂ)^m :=
    h (Units.mk0 2 (by norm_num))
  have h2' : (2 : ℝ)^n = (2 : ℝ)^m := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h2
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h2'

theorem independent_zpow :
    LinearIndependent ℂ (fun n : ℤ => fun z : ℂˣ => (z : ℂ)^n) := by
  let f (n : ℤ) : ℂˣ →* ℂ :=
    ⟨⟨fun z => (z : ℂ)^n, one_zpow _⟩, fun _ _ => mul_zpow ..⟩
  exact (linearIndependent_monoidHom ℂˣ ℂ).comp f
    (fun _ _ h => zpow_distinct (DFunLike.congr_fun h))

/-- Extraction of Laurent coefficient of exponent n. Only determined on Laurent polynomials. -/
def laurent (n : ℤ) : Dual ℂ (ℂˣ → ℂ) :=
  ((Basis.span independent_zpow).coord n).exists_extend.choose

@[simp] theorem laurent_zpow (n m : ℤ) :
    laurent n (fun z => (z : ℂ)^m) = if m = n then 1 else 0 := by
  have h := LinearMap.congr_fun
    ((Basis.span independent_zpow).coord n).exists_extend.choose_spec
    (Basis.span independent_zpow m)
  rw [Basis.coord_apply, Basis.repr_self_apply, Basis.span_apply] at h
  exact h

@[simp] theorem laurent_pow (n : ℤ) (m : ℕ) :
    laurent n (fun z => (z : ℂ)^m) = if m = n then 1 else 0 := by
  simpa using laurent_zpow n (m : ℤ)

theorem map_mul_right_fun (l : (X → ℂ) →ₗ[ℂ] V) (f : X → ℂ) (c : ℂ) :
    l (fun x => f x * c) = c • l f := by
  rw [← map_mul_fun]
  congr; funext; exact mul_comm ..

end

end OAI.RepresentationTheory.Algebraic

/-! Regularity of the line and the torus. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

def line : CoordinateRing ℂ := Algebra.adjoin ℂ {fun z => z}

def puncturedLine : CoordinateRing ℂˣ := Algebra.adjoin ℂ {fun z => z.val, fun z => z.inv}

variable {X V : Type} [AddCommGroup V] [Module ℂ V] {O : CoordinateRing X}

theorem line_var : IsPolynomial line (fun z => z) :=
  IsPolynomial.scalar.mpr (Algebra.subset_adjoin rfl)

theorem reg_line {f : X → ℂ} : IsRegular O line f ↔ IsPolynomial O f := by
  refine ⟨fun h => line_var.comp h, fun h => IsRegular.adjoin ?_⟩
  rintro _ rfl; exact IsPolynomial.scalar.mp h

theorem puncturedLine_val : IsPolynomial puncturedLine (fun z => z.val) :=
  IsPolynomial.scalar.mpr (Algebra.subset_adjoin (Or.inl rfl))

theorem puncturedLine_inv : IsPolynomial puncturedLine (fun z => z.inv) :=
  IsPolynomial.scalar.mpr (Algebra.subset_adjoin (Or.inr rfl))

theorem reg_puncturedLine {f : X → ℂˣ} :
    IsRegular O puncturedLine f ↔ IsPolynomial O (fun x => (f x).val) ∧ IsPolynomial O
      (fun x => (f x).inv) := by
  refine ⟨fun h => ⟨puncturedLine_val.comp h, puncturedLine_inv.comp h⟩,
    fun ⟨h, h'⟩ => IsRegular.adjoin ?_⟩
  rintro _ (rfl|rfl)
  · exact IsPolynomial.scalar.mp h
  · exact IsPolynomial.scalar.mp h'

theorem puncturedLine_regular : RegularGroup puncturedLine where
  reg_mul := reg_puncturedLine.mpr
    ⟨(puncturedLine_val.comp IsRegular.fst).mul (puncturedLine_val.comp IsRegular.snd),
     (puncturedLine_inv.comp IsRegular.snd).mul (puncturedLine_inv.comp IsRegular.fst)⟩
  reg_inv := reg_puncturedLine.mpr ⟨puncturedLine_inv, puncturedLine_val⟩

theorem puncturedLine_zpow (n : ℤ) : IsPolynomial puncturedLine (fun z => z.val ^ n) := by
  cases n with
  | ofNat n => exact puncturedLine_val.pow n
  | negSucc n =>
    exact (puncturedLine_inv.pow (n+1)).congr fun z => by simp

theorem line_span :
    line.toSubmodule ≤ Submodule.span ℂ (Set.range fun n : ℕ => fun z => z ^ n) := by
  rw [line, Algebra.adjoin_eq_span]
  apply Submodule.span_mono
  intro f hf
  change f ∈ Submonoid.closure _ at hf
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain rfl := hf
    exact ⟨1, by ext; simp⟩
  | one => exact ⟨0,by ext; simp⟩
  | mul f g _ _ ih ih' =>
    obtain ⟨i, rfl⟩ := ih; obtain ⟨j, rfl⟩ := ih'
    exact ⟨i+j, funext fun z => pow_add ..⟩

theorem puncturedLine_span :
    puncturedLine.toSubmodule ≤ Submodule.span ℂ (Set.range fun n : ℤ => fun z => z.val ^ n) := by
  rw [puncturedLine, Algebra.adjoin_eq_span]
  apply Submodule.span_mono
  intro f hf
  change f ∈ Submonoid.closure _ at hf
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with rfl|rfl
    · exact ⟨1, by ext; simp⟩
    · exact ⟨-1, by ext; simp⟩
  | one => exact ⟨0,by ext; simp⟩
  | mul f g _ _ ih ih' =>
    obtain ⟨i, rfl⟩ := ih; obtain ⟨j, rfl⟩ := ih'
    exact ⟨i+j, funext fun z => zpow_add₀ z.ne_zero ..⟩

@[elab_as_elim] theorem IsPolynomial.induction_span {I : Type} {b : I → X → ℂ}
    (hs : O.toSubmodule ≤ Submodule.span ℂ (Set.range b))
    {f : X → V} (hf : IsPolynomial O f)
    {P : (X → V) → Prop} (zero : P (fun _ => 0))
    (add : ∀ f g, P f → P g → P (fun x => f x + g x))
    (gen : ∀ i v, P (fun x => b i x • v)) : P f := by
  induction hf with
  | gen h v =>
    have h' := hs h
    clear h
    induction h' using Submodule.span_induction generalizing v with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact gen i v
    | zero => simpa
    | add _ _ _ _ ih ih' =>
      simpa only [Pi.add_apply, add_smul] using add _ _ (ih v) (ih' v)
    | smul c _ _ ih =>
      simpa only [Pi.smul_apply, smul_eq_mul, ← smul_assoc, mul_comm] using ih (c • v)
  | add _ _ ih ih' => exact add _ _ ih ih'

theorem line_eval_zero {f : ℂ → V} (hf : IsPolynomial line f) :
    integrate (laurent 0) (fun z => f z.val) = f 0 := by
  refine IsPolynomial.induction_span line_span hf ?_ ?_ ?_
  · exact map_zero _
  · intro f g h h'
    rw [map_add_fun, h, h']
  · intro n v
    rw [integrate_gen, laurent_pow]
    cases n <;> simp
    omega

theorem line_no_pole {f : ℂ → V} (hf : IsPolynomial line f) (n : ℤ) (hn : n < 0) :
    integrate (laurent n) (fun z => f z.val) = 0 := by
  refine IsPolynomial.induction_span line_span hf ?_ ?_ ?_
  · exact map_zero _
  · intro f g h h'
    rw [map_add_fun, h, h', add_zero]
  · intro i v
    rw [integrate_gen, laurent_pow, ite_eq_right (by omega), zero_smul]

theorem puncturedLine_sum {f : ℂˣ → V} (hf : IsPolynomial puncturedLine f) :
    ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∀ z : ℂˣ,
      ∑ n ∈ t, z.val ^ n • integrate (laurent n) f = f z := by
  refine IsPolynomial.induction_span puncturedLine_span hf ?_ ?_ ?_
  · refine ⟨∅, fun t _ z => ?_⟩
    change ∑ n ∈ t, z.val ^ n • integrate (laurent n) (0 : ℂˣ → V) = 0
    simp
  · rintro f g ⟨s, h⟩ ⟨s', h'⟩
    refine ⟨s ∪ s', fun t ht z => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp ht
    simp only [map_add_fun, smul_add, Finset.sum_add_distrib, h _ h₁, h' _ h₂]
  · intro n v
    refine ⟨{n}, fun t ht z => ?_⟩
    simp only [integrate_gen, laurent_zpow]
    rw [Finset.sum_eq_single_of_mem n (ht (by simp))]
    · simp
    · intro i _ hn; simp [hn.symm]

theorem puncturedLine_translate {f : ℂˣ → V} (hf : IsPolynomial puncturedLine f) (z : ℂˣ) (n : ℤ) :
    integrate (laurent n) (fun t => f (z*t)) =
      z.val ^ n • integrate (laurent n) f := by
  refine IsPolynomial.induction_span puncturedLine_span hf ?_ ?_ ?_
  · rw [show (fun _ : ℂˣ => (0 : V)) = 0 from rfl, map_zero, smul_zero]
  · intro f g h h'
    rw [map_add_fun, h, h', map_add_fun, smul_add]
  · intro i v
    rw [integrate_gen, integrate_gen]
    simp only [Units.val_mul, mul_zpow, map_mul_fun, laurent_zpow]
    split
    · subst i; simp
    · simp

def puncturedLine_red : Reductive puncturedLine where
  toRegularGroup := puncturedLine_regular
  mean := laurent 0
  mean_one := by
    change laurent 0 (fun _ => 1) = 1
    simpa using laurent_zpow 0 0
  left_invariant hf z := by simpa using puncturedLine_translate (IsPolynomial.scalar.mpr hf) z 0

namespace RationalRep
variable (ρ : RationalRep puncturedLine V)

def weightSpace (n : ℤ) : Submodule ℂ V where
  carrier := {v | ∀ z : ℂˣ, ρ z v = z.val ^ n • v}
  add_mem' h h' z := by rw [map_add,h,h',smul_add]
  zero_mem' _ := by simp
  smul_mem' c v h z := by rw [map_smul,h,smul_comm]

def weightProj (n : ℤ) : V →ₗ[ℂ] V := ρ.project (laurent n)

theorem weightProj_mem (n : ℤ) (v : V) : ρ.weightProj n v ∈ ρ.weightSpace n := by
  intro z
  refine (integrate_map (laurent n) (ρ.poly v) (ρ z)).symm.trans ?_
  simpa only [ρ.mul] using! puncturedLine_translate (ρ.poly v) z n

theorem weightProj_wt (n : ℤ) {m : ℤ} {v : V} (hv : v ∈ ρ.weightSpace m) :
    ρ.weightProj n v = if m = n then v else 0 := by
  change integrate _ (fun z => ρ z v) = _
  rw [funext hv, integrate_gen, laurent_zpow]
  split <;> simp

theorem sum_weightProj (v : V) : ∃ s : Finset ℤ, ∑ n ∈ s, ρ.weightProj n v = v := by
  obtain ⟨s, h⟩ := puncturedLine_sum (ρ.poly v)
  exact ⟨s, by simpa using! h s (by rfl) 1⟩

theorem weightProj_ext {v w : V} (h : ∀ n, ρ.weightProj n v = ρ.weightProj n w) : v = w := by
  obtain ⟨s, e⟩ := ρ.sum_weightProj (v-w)
  simpa [map_sub, h, eq_comm (a := (0 : V)), sub_eq_zero] using e

theorem induction_wt (v : V) {P : V → Prop} (add : ∀ x y, P x → P y → P (x+y))
    (wt : ∀ n v, v ∈ ρ.weightSpace n → P v) : P v := by
  obtain ⟨s, e⟩ := ρ.sum_weightProj v
  rw [← e]
  clear e
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact wt 0 _ (Submodule.zero_mem _)
  | @insert _ _ h ih => rw [Finset.sum_insert h]; exact add _ _ (wt _ _ (ρ.weightProj_mem _ _)) ih

end RationalRep

end

end OAI.RepresentationTheory.Algebraic

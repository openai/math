module

public import Mathlib.RingTheory.MvPowerSeries.GaussNorm
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.HodgeTate.Torus

open Arith.Local

variable {w : ℕ} {p : Nat.Primes}
scoped instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

abbrev Multi (w : ℕ) := Fin (w+1) →₀ ℕ
abbrev Series (w : ℕ) (p : Nat.Primes) := MvPowerSeries (Fin (w+1)) (Qpbar p)

open MvPowerSeries

def Good (f : Series w p) : Prop :=
  (∃ r, ∀ i, ‖coeff i f‖ ≤ r) ∧
  ∃ F : IntermediateField ℚ_[p.val] (Qpbar p),
    Module.Finite ℚ_[p.val] F ∧ ∀ i, coeff i f ∈ F

abbrev SubfieldOfConstants (p : Nat.Primes) := IntermediateField ℚ_[p.val] (Qpbar p)

def coeffsIn (w : ℕ) {p : Nat.Primes} (F : SubfieldOfConstants p) :
    Subalgebra ℚ_[p.val] (Series w p) where
  carrier := {f | ∀ i, coeff i f ∈ F}
  add_mem' {f g} hf hg i := by rw [map_add]; exact add_mem (hf i) (hg i)
  mul_mem' {f g} hf hg i := by
    rw [coeff_mul]
    exact sum_mem fun _ _ => mul_mem (hf _) (hg _)
  algebraMap_mem' a i := by
    rw [MvPowerSeries.algebraMap_apply]
    rw [coeff_C]
    split
    exact F.algebraMap_mem _
    exact zero_mem F

theorem Good.monoCoeffs {f g : Series w p} (hf : Good f)
    (h : ∀ i, coeff i g = 0 ∨ ∃ j, coeff i g = coeff j f) : Good g := by
  obtain ⟨⟨r, hr⟩, F, hF, h'⟩ := hf
  refine ⟨⟨r, fun i => ?_⟩, F, hF, fun i => ?_⟩
  · rcases h i with h0|⟨j,hj⟩
    · simpa [h0] using (norm_nonneg _).trans (hr 0)
    · rw [hj]; exact hr j
  · rcases h i with h0|⟨j,hj⟩
    · rw [h0]; exact zero_mem _
    · rw [hj]; exact h' j

open IntermediateField in
theorem Good.monomial (d : Multi w) (a : Qpbar p) :
    Good (monomial d a) := by

  refine ⟨⟨‖a‖, fun i => ?_⟩, ℚ_[p.val]⟮a⟯, adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral _), fun i => ?_⟩
  · rw [coeff_monomial]; split <;> simp
  · rw [coeff_monomial]
    split
    exact mem_adjoin_simple_self _ _
    exact zero_mem _

private lemma pair {f g : Series w p} (hf : Good f) (hg : Good g) :
    ∃ F : SubfieldOfConstants p, Module.Finite ℚ_[p.val] F ∧
      f ∈ coeffsIn w F ∧ g ∈ coeffsIn w F := by
  obtain ⟨F,hF,hf'⟩ := hf.2
  obtain ⟨G,hG,hg'⟩ := hg.2
  exact ⟨F ⊔ G, inferInstance, fun i => (show F ≤ F ⊔ G from le_sup_left) (hf' i),
    fun i => (show G ≤ F ⊔ G from le_sup_right) (hg' i)⟩

lemma coeff_mul_bound {f g : Series w p} {a b : ℝ}
    (hf : ∀ i, ‖coeff i f‖ ≤ a) (hg : ∀ i, ‖coeff i g‖ ≤ b) (i) :
    ‖coeff i (f*g)‖ ≤ a*b := by
  have ha := (norm_nonneg _).trans (hf 0)
  have hb := (norm_nonneg _).trans (hg 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) ?_
  intro d _
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha

def good (w : ℕ) (p : Nat.Primes) : Subalgebra (Qpbar p) (Series w p) where
  carrier := {f | Good f}
  add_mem' {f g} (hf : Good f) (hg : Good g) := by
    obtain ⟨F,hF,h₁,h₂⟩ := pair hf hg
    obtain ⟨r,hr⟩ := hf.1
    obtain ⟨s,hs⟩ := hg.1
    refine ⟨⟨max r s, fun i => ?_⟩, F,hF, (coeffsIn w F).add_mem h₁ h₂⟩
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hr i) (hs i))
  mul_mem' {f g} (hf : Good f) (hg : Good g) := by
    obtain ⟨F,hF,h₁,h₂⟩ := pair hf hg
    obtain ⟨r,hr⟩ := hf.1
    obtain ⟨s,hs⟩ := hg.1
    exact ⟨⟨r*s, coeff_mul_bound hr hs⟩, F,hF, (coeffsIn w F).mul_mem h₁ h₂⟩
  algebraMap_mem' a := by rw [← c_eq_algebraMap]; exact Good.monomial 0 a

scoped instance mvDomain {σ : Type*} {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _

def PS (w : ℕ) (p : Nat.Primes) : Type := good w p
deriving CommRing, Algebra (Qpbar p)

namespace PS

def series : PS w p →ₐ[Qpbar p] Series w p := (good w p).val

lemma series_injective : Function.Injective (@series w p) := Subtype.val_injective

lemma isGood (f : PS w p) : Good (series f) := f.property

instance : IsDomain (PS w p) := Function.Injective.isDomain series series_injective

def ofSeries (s : Series w p) (hs : Good s) : PS w p := ⟨s,hs⟩

@[simp] lemma series_ofSeries (s : Series w p) (hs : Good s) :
    series (ofSeries s hs) = s := rfl

@[simp] lemma series_algebraMap (a : Qpbar p) :
    series (algebraMap (Qpbar p) (PS w p) a) = C a := by
  rw [AlgHom.commutes, ← c_eq_algebraMap]

@[ext] lemma ext {f g : PS w p} (h : ∀ i, coeff i (series f) = coeff i (series g)) :
    f = g :=
  series_injective (MvPowerSeries.ext h)

def mon (i : Multi w) (a : Qpbar p) : PS w p :=
  ofSeries _ (Good.monomial i a)

@[simp] lemma series_mon (i : Multi w) (a : Qpbar p) :
    series (mon i a) = monomial i a := rfl

def X (i : Fin (w+1)) : PS w p := mon (Finsupp.single i 1) 1

@[simp] lemma series_X (i : Fin (w+1)) :
    series (X i : PS w p) = MvPowerSeries.X i := rfl

instance : Norm (PS w p) := ⟨fun f => ⨆ i, ‖coeff i (series f)‖⟩

lemma coeff_le (f : PS w p) (i) : ‖coeff i (series f)‖ ≤ ‖f‖ :=
  le_ciSup (f := fun i => ‖coeff i (series f)‖) (by obtain ⟨r,h⟩ := f.isGood.1; exact ⟨r, Set.forall_mem_range.mpr h⟩) i

lemma bound (f : PS w p) {r : ℝ} (h : ∀ i, ‖coeff i (series f)‖ ≤ r) : ‖f‖ ≤ r :=
  ciSup_le h

private theorem compact_peak {K I : Type*} [NormedField K] [IsUltrametricDist K]
    [ProperSpace K] [Nonempty I] (g : I → K) (hb : ∃ r, ∀ i, ‖g i‖ ≤ r) :
    ∃ i, ∀ j, ‖g j‖ ≤ ‖g i‖ := by
  obtain ⟨r,h⟩ := hb
  have hc : IsCompact (closure (Set.range g)) :=
    (isCompact_closedBall (0 : K) r).closure_of_subset (Set.range_subset_iff.mpr
      (by simpa [Metric.mem_closedBall]))
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn (Set.range_nonempty _).closure continuous_norm.continuousOn
  have h' j := hmax (subset_closure (Set.mem_range_self j))
  by_cases hpos : 0 < ‖x‖
  · obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp hx ‖x‖ hpos
    refine ⟨i, fun j => (h' j).trans ?_⟩
    rw [dist_eq_norm] at hi
    have hs := IsUltrametricDist.norm_add_le_max (x - g i) (g i)
    rw [sub_add_cancel, le_max_iff] at hs
    exact hs.resolve_left hi.not_ge
  · exact ⟨Classical.ofNonempty, fun j => (h' j).trans ((not_lt.mp hpos).trans (norm_nonneg _))⟩

theorem peak (f : PS w p) : ∃ i, ‖coeff i (series f)‖ = ‖f‖ := by
  obtain ⟨_,F,hF,h⟩ := f.isGood
  obtain ⟨i,hi⟩ := compact_peak (fun i => (⟨_,h i⟩ : F)) f.isGood.1
  exact ⟨i, le_antisymm (f.coeff_le i) (f.bound hi)⟩

private theorem first_peak (f : PS w p) :
    ∃ i, ‖coeff i (series f)‖ = ‖f‖ ∧
      ∀ j, toLex j < toLex i → ‖coeff j (series f)‖ < ‖f‖ := by
  obtain ⟨i,hi,h⟩ := (wellFounded_lt.onFun (f := fun i : Multi w => toLex i)).has_min
    {i | ‖coeff i (series f)‖ = ‖f‖} f.peak
  exact ⟨i,hi,fun j hj => (f.coeff_le j).lt_of_ne fun he => h j he hj⟩

lemma pos {f : PS w p} (hf : f ≠ 0) : 0 < ‖f‖ := by
  by_contra! h
  exact hf (ext fun i => by simpa using (f.coeff_le i).trans h)

lemma zero : ‖(0 : PS w p)‖ = 0 := by
  obtain ⟨_,h⟩ := peak (0 : PS w p)
  simpa using h.symm

lemma product (f g : PS w p) : ‖f*g‖ = ‖f‖ * ‖g‖ := by
  refine le_antisymm ((f*g).bound ?_) ?_
  · rw [map_mul]
    exact coeff_mul_bound f.coeff_le g.coeff_le
  by_cases hf : f = 0
  · simp [hf, zero]
  by_cases hg : g = 0
  · simp [hg, zero]
  obtain ⟨i,hi,hi'⟩ := first_peak f
  obtain ⟨j,hj,hj'⟩ := first_peak g
  apply le_trans _ ((f*g).coeff_le (i+j))
  rw [map_mul, antidiagonal_dominant norm (series f) (series g) i j IsUltrametricDist.norm_add_le_max norm_mul
    (fun a => (norm_neg a).symm), norm_mul, hi, hj]
  rintro ⟨k,l⟩ hkl h
  have he : k+l = i+j := Finset.mem_antidiagonal.mp hkl
  rw [norm_mul, hi, hj]
  by_cases hk : toLex k < toLex i
  · exact (mul_le_mul_of_nonneg_left (g.coeff_le l) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (hi' k hk) (pos hg))
  have hl : toLex l < toLex j := by
    have he' : toLex k + toLex l = toLex i + toLex j := congrArg toLex he
    by_contra! hge
    have : k = i := toLex.injective (le_antisymm
      ((add_le_add_iff_right (toLex l)).mp (he'.le.trans (by gcongr))) (not_lt.mp hk))
    subst k
    cases add_left_cancel he
    exact h rfl
  rw [mul_comm, mul_comm ‖f‖]
  exact (mul_le_mul_of_nonneg_left (f.coeff_le k) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (hj' l hl) (pos hf))

lemma sumBound (f g : PS w p) : ‖f+g‖ ≤ max ‖f‖ ‖g‖ := by
  apply bound
  intro i
  rw [map_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (f.coeff_le i) (g.coeff_le i))

lemma nonneg (f : PS w p) : 0 ≤ ‖f‖ := (norm_nonneg _).trans (f.coeff_le 0)

def absolute (w : ℕ) (p : Nat.Primes) : AbsoluteValue (PS w p) ℝ where
  toFun := norm
  nonneg' := nonneg
  map_mul' := product
  eq_zero' _ := ⟨fun hf => by_contradiction fun h => (pos h).ne' hf, fun hf => hf ▸ zero⟩
  add_le' f g := (sumBound f g).trans (max_le (le_add_of_nonneg_right (nonneg g))
    (le_add_of_nonneg_left (nonneg f)))

lemma nonarch : IsNonarchimedean (absolute w p) := sumBound

instance : NormedCommRing (PS w p) where
  toCommRing := inferInstance
  toNorm := inferInstance
  __ := (absolute w p).toNormedRing

instance : NormMulClass (PS w p) := ⟨product⟩

instance : NormOneClass (PS w p) := ⟨map_one (absolute w p)⟩

instance : IsUltrametricDist (PS w p) :=
  .isUltrametricDist_of_isNonarchimedean_norm sumBound

@[simp] lemma norm_mon (i : Multi w) (a : Qpbar p) : ‖mon i a‖ = ‖a‖ := by
  refine le_antisymm (bound _ fun j => ?_) ?_
  · rw [series_mon, coeff_monomial]; split <;> simp
  · simpa [coeff_monomial] using coeff_le (mon i a) i

instance : NormedAlgebra (Qpbar p) (PS w p) where
  norm_smul_le a f := by
    have he : algebraMap (Qpbar p) (PS w p) a = mon 0 a := by
      apply series_injective; rw [series_algebraMap]; rfl
    rw [Algebra.smul_def, he, norm_mul, norm_mon]

@[simp] lemma norm_X (i : Fin (w+1)) : ‖(X i : PS w p)‖ = 1 := by simp [X]

end PS

def Germ (w : ℕ) (p : Nat.Primes) : Type := FractionRing (PS w p)
deriving Field, Algebra (PS w p), Algebra (Qpbar p)

namespace Germ

instance : IsFractionRing (PS w p) (Germ w p) :=
  (inferInstance : IsFractionRing (PS w p) (FractionRing (PS w p)))

instance : IsScalarTower (Qpbar p) (PS w p) (Germ w p) :=
  (inferInstance : IsScalarTower (Qpbar p) (PS w p) (FractionRing (PS w p)))

instance : NormedField (Germ w p) where
  toField := inferInstance
  __ := (Gauss.fracAbs (PS.absolute w p) PS.nonarch (Germ w p)).toNormedField

instance : IsUltrametricDist (Germ w p) :=
  .isUltrametricDist_of_isNonarchimedean_norm (Gauss.nonarch_fracAbs (PS.absolute w p) PS.nonarch (Germ w p))

@[simp] lemma norm_PS (f : PS w p) : ‖algebraMap (PS w p) (Germ w p) f‖ = ‖f‖ :=
  Gauss.fracAbs_algebraMap _ PS.nonarch _ _

instance : NormedAlgebra (Qpbar p) (Germ w p) where
  norm_smul_le a f := by
    rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply _ (PS w p) (Germ w p),
      norm_PS, norm_algebraMap']

instance : NontriviallyNormedField (Germ w p) where
  non_trivial := by
    obtain ⟨x,h⟩ := NormedField.exists_one_lt_norm (Qpbar p)
    exact ⟨algebraMap (Qpbar p) _ x, by rwa [norm_algebraMap']⟩

instance : CharZero (Germ w p) := ⟨fun _ _ h => Nat.cast_injective (R := Qpbar p)
  ((algebraMap (Qpbar p) (Germ w p)).injective (by simpa using h))⟩

end Germ

namespace PS

def germ : PS w p →ₐ[Qpbar p] Germ w p := IsScalarTower.toAlgHom _ _ _

lemma germ_injective : Function.Injective (@germ w p) :=
  IsFractionRing.injective _ _

@[simp] lemma norm_germ (f : PS w p) : ‖f.germ‖ = ‖f‖ := Germ.norm_PS f

@[simp] lemma germ_eq_zero (f : PS w p) : f.germ = 0 ↔ f = 0 :=
  map_eq_zero_iff germ germ_injective

end PS

namespace Germ

def X (i : Fin (w+1)) : Germ w p := PS.germ (PS.X i)

@[simp] lemma norm_X (i : Fin (w+1)) : ‖(X i : Germ w p)‖ = 1 := by simp [X]

@[simp] lemma X_ne_zero (i : Fin (w+1)) : (X i : Germ w p) ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

variable {L : Type*} [Field L]

def lift (φ : PS w p →+* L) (hφ : Function.Injective φ) : Germ w p →+* L :=
  IsFractionRing.lift hφ

@[simp] lemma lift_germ (φ : PS w p →+* L) (hφ : Function.Injective φ) (f : PS w p) :
    lift φ hφ f.germ = φ f :=
  IsFractionRing.lift_algebraMap _ _

lemma exists_div (x : Germ w p) :
    ∃ f g : PS w p, g ≠ 0 ∧ x = f.germ / g.germ := by
  obtain ⟨f,g,hg,h⟩ := IsFractionRing.div_surjective (A := PS w p) x
  exact ⟨f,g,nonZeroDivisors.ne_zero hg,h.symm⟩

end Germ

abbrev Formal (w : ℕ) (R : Type*) [CommRing R] :=
  FractionRing (MvPowerSeries (Fin (w+1)) R)

variable {R : Type*} [CommRing R] [IsDomain R]

def formalBase : MvPowerSeries (Fin (w+1)) R →+* Formal w R := algebraMap _ _

omit [IsDomain R] in
lemma formalBase_injective : Function.Injective (formalBase (w := w) (R := R)) :=
  IsFractionRing.injective _ _

def toFormal (ρ : Qpbar p →+* R) : Germ w p →+* Formal w R :=
  Germ.lift ((formalBase.comp (MvPowerSeries.map ρ)).comp PS.series.toRingHom)
    (by
      intro f g h
      apply PS.ext
      have hh : MvPowerSeries.map ρ (PS.series f) = MvPowerSeries.map ρ (PS.series g) :=
        formalBase_injective h
      intro i
      exact ρ.injective (by simpa using congrArg (coeff i) hh))

@[simp] lemma toFormal_germ (ρ : Qpbar p →+* R) (f : PS w p) :
    toFormal ρ f.germ = formalBase (MvPowerSeries.map ρ f.series) := by
  rw [toFormal, Germ.lift_germ]
  rfl

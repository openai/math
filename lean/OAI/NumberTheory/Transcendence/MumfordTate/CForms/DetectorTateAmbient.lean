module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
## Laurent series on tori

We organize the simultaneous coefficients in q and unit coordinates by a single
lattice. This file is ambient algebra for the cubical Tate detector: monomial maps,
convolution, Euler operators, Frobenius expansion. The final sections check
integrality and Frobenius congruence over the rationals and introduce variants
without torus variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate

open LaurentSeries HahnSeries

abbrev Exponent (n : ℕ) := Fin n → ℤ
abbrev Lattice (n : ℕ) := ℤ × Exponent n
abbrev Torus (n : ℕ) (K : Type*) [Semiring K] := AddMonoidAlgebra K (Exponent n)
abbrev Ambient (n : ℕ) (K : Type*) [CommRing K] := LaurentSeries (Torus n K)

namespace Ambient

variable {n : ℕ} {K L : Type*} [CommRing K] [CommRing L]

def c (i : Lattice n) : Ambient n K →+ K where
  toFun x := (x.coeff i.1).coeff i.2
  map_zero' := rfl
  map_add' _ _ := rfl

lemma c_def (i : Lattice n) (x : Ambient n K) :
    c i x = (x.coeff i.1).coeff i.2 := rfl

lemma c_ext {x y : Ambient n K} (h : ∀ i, c i x = c i y) : x = y :=
  HahnSeries.ext <| funext fun i => AddMonoidAlgebra.ext <| Finsupp.ext fun j => h (i,j)

lemma hasOrder_iff_c {x : Ambient n K} {d : ℤ} :
    HasOrder x d ↔ ∀ i, i.1 < d → c i x = 0 := by
  rw [hasOrder_iff]
  exact ⟨fun h i hi ↦ by rw [c_def, h _ hi]; rfl,
    fun h j hj ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ h (j,k) hj⟩

lemma c_mul_exists (x y : Ambient n K) (k : Lattice n) :
    ∃ s : Finset (Lattice n),
      (∀ i, c i x ≠ 0 → c (k-i) y ≠ 0 → i ∈ s) ∧
      c k (x*y) = ∑ i ∈ s, c i x * c (k-i) y := by
  let eqv := (Equiv.sigmaEquivProd ℤ (Exponent n)).toEmbedding
  let z := (Finset.Icc x.order (k.1-y.order)).sigma fun j => (x.coeff j).coeff.support
  refine ⟨z.map eqv, fun i hx hy => ?_, ?_⟩
  · have h₁ := not_lt.mp <| mt (hasOrder_iff_c.mp (hasOrder_order x) i) hx
    have h₂ : i.1 ≤ k.1 - y.order :=
      le_sub_comm.mp (not_lt.mp <| mt (hasOrder_iff_c.mp (hasOrder_order y) (k-i)) hy)
    exact Finset.mem_map.mpr ⟨⟨i.1,i.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂⟩, Finsupp.mem_support_iff.mpr hx⟩, rfl⟩
  · rw [Finset.sum_map, c_def, (hasOrder_order x).coeff_mul (hasOrder_order y),
      Finset.sum_sigma]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, neg_add_eq_sub]
    rfl

lemma c_mul (x y : Ambient n K) (k : Lattice n) :
    c k (x*y) = ∑ᶠ i, c i x * c (k-i) y := by
  obtain ⟨s,hs,e⟩ := c_mul_exists x y k
  rw [e, finsum_eq_sum_of_support_subset]
  intro i hi
  obtain ⟨hx,hy⟩ := ne_zero_and_ne_zero_of_mul (Function.mem_support.mp hi)
  exact hs i hx hy

lemma c_mul_of_subset (x y : Ambient n K) (k : Lattice n) (s : Finset (Lattice n))
    (hs : ∀ i, c i x ≠ 0 → c (k-i) y ≠ 0 → i ∈ s) :
    c k (x*y) = ∑ i ∈ s, c i x * c (k-i) y := by
  rw [c_mul, finsum_eq_sum_of_support_subset]
  intro i hi
  obtain ⟨hx,hy⟩ := ne_zero_and_ne_zero_of_mul (Function.mem_support.mp hi)
  exact hs i hx hy

def mono (i : Lattice n) (a : K) : Ambient n K :=
  single i.1 <| AddMonoidAlgebra.single i.2 a

lemma c_mono (i j : Lattice n) (a : K) :
    c i (mono j a) = if j = i then a else 0 := by
  rcases j with ⟨j₁,j₂⟩
  rcases i with ⟨i₁,i₂⟩
  by_cases h : j₁ = i₁
  · subst j₁; simp [c_def, mono, Finsupp.single_apply]
  · simp [c_def, mono, h, coeff_single_of_ne (Ne.symm h)]

lemma algebraMap_eq_mono (a : K) : algebraMap K (Ambient n K) a = mono 0 a := rfl

lemma c_one (i : Lattice n) :
    c i (1 : Ambient n K) = if 0 = i then 1 else 0 :=
  c_mono i 0 (1:K)

lemma mono_mul (i j : Lattice n) (a b : K) :
    mono i a * mono j b = mono (i+j) (a*b) := by
  rw [mono,mono,single_mul_single,AddMonoidAlgebra.single_mul_single]
  rfl

lemma c_smul (a : K) (i : Lattice n) (x : Ambient n K) : c i (a • x) = a * c i x := rfl

def coeffMap (f : K →+* L) : Ambient n K →+* Ambient n L :=
  mapHom (AddMonoidAlgebra.mapRingHom _ f)

lemma c_coeffMap (f : K →+* L) (x : Ambient n K) (i : Lattice n) :
    c i (coeffMap f x) = f (c i x) := rfl

/-! We need also image-lifting and additive (lattice) weights. -/


def smaller (x : Ambient n K) (d : Lattice n → L) (h : ∀ i, c i x = 0 → d i = 0) :
    Ambient n L :=
  mkOfBound (fun j ↦ AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset
    (x.coeff j).coeff.support (fun k => d (j,k))
    (fun k hk => Finsupp.mem_support_iff.mpr <| mt (h (j,k)) hk)) x.order
    (fun j hj => AddMonoidAlgebra.ext <| Finsupp.ext fun k =>
      h (j,k) (hasOrder_iff_c.mp (hasOrder_order x) _ hj))

lemma c_smaller (x : Ambient n K) (d : Lattice n → L) (h) (i) :
    c i (smaller x d h) = d i := rfl

lemma range_coeffMap (f : K →+* L) (x : Ambient n L) (hx : ∀ i, c i x ∈ Set.range f) :
    ∃ y, coeffMap f y = x := by
  have hex (i) : ∃ a, f a = c i x ∧ (c i x = 0 → a = 0) := by
    by_cases h : c i x = 0
    · exact ⟨0, by simp [h], fun _ => rfl⟩
    obtain ⟨a,ha⟩ := hx i
    exact ⟨a,ha,by simp [h]⟩
  choose d hd hd' using hex
  exact ⟨smaller x d hd', c_ext hd⟩

def weight (w : Lattice n →+ ℤ) (x : Ambient n K) : Ambient n K :=
  smaller x (fun i => w i * c i x) (fun _ h ↦ by rw [h,mul_zero])

lemma c_weight (w : Lattice n →+ ℤ) (x : Ambient n K) (i : Lattice n) :
    c i (weight w x) = w i * c i x := rfl

lemma weight_mul (w : Lattice n →+ ℤ) (x y : Ambient n K) :
    weight w (x*y) = x * weight w y + weight w x * y := by
  refine c_ext fun k ↦ ?_
  obtain ⟨s,hs,e⟩ := c_mul_exists x y k
  have sub (z : Ambient n K) (i : Lattice n) :
      c i (weight w z) ≠ 0 → c i z ≠ 0 := mt (fun h => by rw [c_weight,h,mul_zero])
  rw [c_weight,e,map_add,c_mul_of_subset x _ _ s (fun i h h' => hs i h (sub _ _ h')),
    c_mul_of_subset _ y _ s (fun i h => hs i (sub _ _ h)), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c_weight,c_weight,map_sub,Int.cast_sub]
  ring

/-! ### Frobenius expansion -/

def torExpand (p : ℕ) : Torus n K →+* Torus n K :=
  AddMonoidAlgebra.mapDomainRingHom K (nsmulAddMonoidHom p)

def stretch (p : ℕ+) : Ambient n K →+* Ambient n K :=
  (mapHom (torExpand p)).comp (expand p).toRingHom

lemma c_stretch (p : ℕ+) (i : Lattice n) (x : Ambient n K) :
    c (p.val • i) (stretch p x) = c i x := by
  change (Finsupp.mapDomain (fun j => p.val • j)
    ((expand p x).coeff (p.val • i.1)).coeff) (p.val • i.2) = _
  rw [Finsupp.mapDomain_apply_of_injective (nsmul_right_injective p.ne_zero), nsmul_eq_mul, coeff_expand_mul]
  rfl

lemma c_stretch_of_not (p : ℕ+) {i : Lattice n} (h : i ∉ Set.range (p.val • ·))
    (x : Ambient n K) : c i (stretch p x) = 0 := by
  change (Finsupp.mapDomain (fun j => p.val • j)
    ((expand p x).coeff i.1).coeff) i.2 = 0
  by_cases h₁ : (p.val : ℤ) ∣ i.1
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    obtain ⟨j,hj⟩ := h₁
    rw [← nsmul_eq_mul] at hj
    rintro ⟨k,hk⟩
    exact h ⟨(j,k), Prod.ext hj.symm hk⟩
  · rw [coeff_expand_of_not_dvd _ _ h₁]
    simp


lemma coeffMap_stretch (f : K →+* L) (p : ℕ+) (x : Ambient n K) :
    coeffMap f (stretch p x) = stretch p (coeffMap f x) := by
  refine c_ext fun i => ?_
  rw [c_coeffMap]
  by_cases h : i ∈ Set.range (p.val • ·)
  · obtain ⟨i,rfl⟩ := h; rw [c_stretch,c_stretch,c_coeffMap]
  · rw [c_stretch_of_not _ h,c_stretch_of_not _ h,map_zero]

lemma mapHom_expand_frobenius (p : ℕ+) [ExpChar K p.val] (x : K⸨X⸩) :
    mapHom (frobenius K p.val) (expand p x) = x ^ p.val := by
  obtain ⟨f,hf⟩ := (hasOrder_order x).exists_single_mul_eq
  have e : PowerSeries.map (frobenius K p.val) (PowerSeries.expand p.val p.ne_zero f) =
      f ^ p.val := MvPowerSeries.map_frobenius_expand _ _
  rw [← hf,map_mul,expand_single,expand_coe,map_mul,mapHom_single,map_one,mapHom_coe,e,
    mul_pow,single_pow,one_pow,nsmul_eq_mul,map_pow]

lemma stretch_eq_pow (p : ℕ+) [CharP K p.val] [Fact p.val.Prime]
    (hk : ∀ a : K, a ^ p.val = a) (x : Ambient n K) :
    stretch p x = x ^ p.val := by
  have : CharP (Torus n K) p.val :=
    ⟨fun a => by
      rw [← map_natCast (AddMonoidAlgebra.singleZeroRingHom : K →+* _),
        ← CharP.cast_eq_zero_iff K]
      change AddMonoidAlgebra.single 0 _ = _ ↔ _
      simp⟩
  have e : torExpand p.val = frobenius (Torus n K) p.val := by
    refine RingHom.ext fun y => ?_
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h h' => rw [map_add,map_add,h,h']
    | single m a =>
      rw [frobenius_def,AddMonoidAlgebra.single_pow,hk]
      exact AddMonoidAlgebra.mapDomain_single
  change mapHom (torExpand _) (expand p x) = _
  rw [e,mapHom_expand_frobenius]


/-! ### Shifted equality

For automorphisms of the exponent group. We need this as a relation only, so
we don't have to characterize allowable support.
-/

def Rel (g : Lattice n ≃+ Lattice n) (x y : Ambient n K) : Prop :=
  ∀ i, c (g i) y = c i x

variable {g g' : Lattice n ≃+ Lattice n} {x x' y y' z : Ambient n K}

lemma Rel.symm (h : Rel g x y) : Rel g.symm y x :=
  fun i => by rw [← h (g.symm i), AddEquiv.apply_symm_apply]

lemma Rel.trans (h : Rel g x y) (h' : Rel g' y z) : Rel (g.trans g') x z :=
  fun i => (h' (g i)).trans (h i)

lemma Rel.unique (h : Rel g x y) (h' : Rel g x z) : y = z :=
  c_ext fun i => (h.symm i).symm.trans (h'.symm i)

lemma Rel.zero : Rel g (0 : Ambient n K) 0 :=
  fun _ => by simp

lemma Rel.one : Rel g (1 : Ambient n K) 1 :=
  fun i => by rw [c_one,c_one]; simp [eq_comm (a := 0) (b := g i), eq_comm (a := 0) (b := i)]

lemma Rel.add (h : Rel g x y) (h' : Rel g x' y') : Rel g (x+x') (y+y') :=
  fun i => by rw [map_add,map_add,h,h']

lemma Rel.neg (h : Rel g x y) : Rel g (-x) (-y) :=
  fun i => by rw [map_neg,map_neg,h]


lemma Rel.mul (h : Rel g x y) (h' : Rel g x' y') : Rel g (x*x') (y*y') := by
  intro i
  rw [c_mul,c_mul,← finsum_comp_equiv g.toEquiv]
  change ∑ᶠ j, c (g j) y * c (g i - g j) y' = _
  simp_rw [← map_sub,h _,h' _]

lemma Rel.stretch (p : ℕ+) (h : Rel g x y) :
    Rel g (stretch p x) (stretch p y) := by
  intro i
  by_cases hi : i ∈ Set.range (p.val • ·)
  · obtain ⟨i,rfl⟩ := hi; rw [map_nsmul,c_stretch,c_stretch,h]
  · rw [c_stretch_of_not _ hi,c_stretch_of_not]
    rintro ⟨j,hj⟩
    exact hi ⟨g.symm j, by dsimp at hj ⊢; rw [← map_nsmul,hj,AddEquiv.symm_apply_apply]⟩

lemma Rel.weight {w w' : Lattice n →+ ℤ} (hw : ∀ i, w' (g i) = w i) (h : Rel g x y) :
    Rel g (weight w x) (weight w' y) :=
  fun i => by rw [c_weight,c_weight,hw,h]

lemma Rel.mono (i : Lattice n) (a : K) : Rel g (mono i a) (mono (g i) a) :=
  fun _ => by rw [c_mono,c_mono]; simp


/-! ### Integrality -/

end Ambient

open Filter

local instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩

def localRat (p : Nat.Primes) : Subring ℚ where
  carrier := {x | padicNorm p x ≤ 1}
  zero_mem' := show padicNorm p 0 ≤ 1 by simp
  one_mem' := show padicNorm p 1 ≤ 1 by simp
  add_mem' ha hb := padicNorm.nonarchimedean.trans (max_le ha hb)
  mul_mem' {x y} ha hb := show padicNorm p (x*y) ≤ 1 by
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_right ha (padicNorm.nonneg _)).trans
      (by rw [one_mul]; exact hb)
  neg_mem' {x} hx := show padicNorm p (-x) ≤ 1 by rwa [padicNorm.neg]

lemma mem_localRat (p : Nat.Primes) (x : ℚ) : x ∈ localRat p ↔ ‖(x : ℚ_[p])‖ ≤ 1 := by
  change padicNorm p x ≤ 1 ↔ _
  rw [Padic.eq_padicNorm]
  norm_cast

lemma eventually_localRat (x : ℚ) : ∀ᶠ p in cofinite, x ∈ localRat p := by
  have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [h.eventually (eventually_gt_atTop x.den)] with p hp
  exact (mem_localRat p x).mpr (Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt x.den_pos hp))

def castLocal (p : Nat.Primes) : localRat p →+* ℤ_[p] where
  toFun x := ⟨(x.val : ℚ_[p]), (mem_localRat _ _).mp x.prop⟩
  map_zero' := PadicInt.ext (Rat.cast_zero)
  map_one' := PadicInt.ext (Rat.cast_one)
  map_add' _ _ := PadicInt.ext (Rat.cast_add _ _)
  map_mul' _ _ := PadicInt.ext (Rat.cast_mul _ _)

def reduceLocal (p : Nat.Primes) : localRat p →+* ZMod p :=
  PadicInt.toZMod.comp (castLocal p)

lemma divided_local (p : Nat.Primes) (x : localRat p) (hx : reduceLocal p x = 0) :
    (p.val : ℚ)⁻¹ * x.val ∈ localRat p := by
  have h : castLocal p x ∈ RingHom.ker PadicInt.toZMod := hx
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at h
  obtain ⟨y,h⟩ := h
  have e : ((x.val : ℚ_[p])) = p.val * (y : ℚ_[p]) := by
    change ((castLocal p x : ℤ_[p]) : ℚ_[p]) = _
    rw [h, PadicInt.coe_mul, PadicInt.coe_natCast]
  rw [mem_localRat,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,e,
    inv_mul_cancel_left₀ (by exact_mod_cast p.prop.ne_zero)]
  exact y.prop


abbrev pp (p : Nat.Primes) : ℕ+ := ⟨p,p.prop.pos⟩

namespace Ambient

variable {n : ℕ}

def integralRing (p : Nat.Primes) : Subring (Ambient n ℚ) :=
  (coeffMap (localRat p).subtype).range

lemma mem_integralRing {p : Nat.Primes} {x : Ambient n ℚ} :
    x ∈ integralRing p ↔ ∀ i, c i x ∈ localRat p := by
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [c_coeffMap]
    exact (c i x).prop
  · intro h
    exact range_coeffMap _ _ fun i => ⟨⟨_,h i⟩,rfl⟩

lemma integralRing_mono (i : Lattice n) {p : Nat.Primes} {x : ℚ}
    (hx : x ∈ localRat p) : mono i x ∈ integralRing p := by
  refine mem_integralRing.mpr fun j => ?_
  rw [c_mono]; split
  · exact hx
  · exact zero_mem _

lemma integralRing_weight (w : Lattice n →+ ℤ) {p : Nat.Primes} {x : Ambient n ℚ}
    (hx : x ∈ integralRing p) : weight w x ∈ integralRing p :=
  mem_integralRing.mpr fun i => mul_mem (intCast_mem _ _) (mem_integralRing.mp hx i)

lemma integralRing_stretch (e : ℕ+) {p : Nat.Primes} {x : Ambient n ℚ}
    (hx : x ∈ integralRing p) : stretch e x ∈ integralRing p := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨stretch e x, coeffMap_stretch ..⟩


lemma integralRing_differential {p : Nat.Primes} {x : Ambient n ℚ}
    (hx : x ∈ integralRing p) :
    (p.val : ℚ)⁻¹ • (stretch (pp p) x - x ^ p.val) ∈ integralRing p := by
  obtain ⟨x,rfl⟩ := hx
  have : Fact (Nat.Prime (pp p).val) := ⟨p.prop⟩
  have hpow (z : ZMod p) : z ^ p.val = z := by
    rw [← frobenius_def, ← ZMod.natCast_zmod_val z, map_natCast]
  have h : coeffMap (reduceLocal p) (stretch (pp p) x - x ^ p.val) = 0 := by
    rw [map_sub,coeffMap_stretch,map_pow,stretch_eq_pow _ hpow]
    exact sub_self _
  refine mem_integralRing.mpr fun i => ?_
  rw [← coeffMap_stretch, ← map_pow, ← map_sub, c_smul, c_coeffMap]
  exact divided_local p _ (by rw [← c_coeffMap, h, map_zero])

end Ambient


/-! ### Sequential completeness in the q direction -/

lemma exists_chain_limit {K : Type*} [CommRing K] (x : ℕ → K⸨X⸩)
    (h : ∀ n, HasOrder (x (n+1) - x n) n) :
    ∃ y, ∀ n, HasOrder (y - x n) n := by
  have chain (j : ℤ) {n : ℕ} (hj : j < n) {m : ℕ} (hm : n ≤ m) :
      (x m).coeff j = (x n).coeff j := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih, ← sub_eq_zero, ← coeff_sub]
      exact (h m).coeff_eq_zero (by omega)
  let a (j : ℤ) := (x (j+1).toNat).coeff j
  have bound : ∀ j < min 0 (x 0).order, a j = 0 := by
    intro j hj
    unfold a
    rw [show (j+1).toNat = 0 by omega]
    exact (hasOrder_order _).coeff_eq_zero (lt_min_iff.mp hj).2
  refine ⟨mkOfBound a _ bound, fun n => hasOrder_iff.mpr fun j hj => ?_⟩
  rw [coeff_sub,coeff_mkOfBound,sub_eq_zero]
  exact (chain j (n := (j+1).toNat) (by omega) (by omega)).symm


/-! ### Series independent of torus variables -/

namespace Ambient

variable {n : ℕ} {K : Type*} [CommRing K]

def ofBase : K⸨X⸩ →+* Ambient n K :=
  mapHom AddMonoidAlgebra.singleZeroRingHom

lemma c_ofBase (x : K⸨X⸩) (i : Lattice n) :
    c i (ofBase x) = if i.2 = 0 then x.coeff i.1 else 0 := by
  change (Finsupp.single 0 (x.coeff i.1)) i.2 = _
  simp [Finsupp.single_apply, eq_comm (a := i.2)]

end Ambient

/-- A rational Laurent series in q with bounded set of denominator primes. -/
def baseRing : Subring ℚ⸨X⸩ where
  carrier := {x | ∀ᶠ p in cofinite, ∀ j, x.coeff j ∈ localRat p}
  zero_mem' := by
    simp only [Set.mem_ofPred]
    exact Eventually.of_forall fun p _ ↦ (localRat p).zero_mem
  one_mem' := by
    simp only [Set.mem_ofPred]
    exact Eventually.of_forall fun p j ↦ by rw [coeff_one]; split <;> simp
  add_mem' hx hy := by
    simp only [Set.mem_ofPred] at *
    exact (Eventually.and hx hy).mono fun _ hp j ↦ add_mem (hp.1 j) (hp.2 j)
  neg_mem' hx := by
    simp only [Set.mem_ofPred] at *
    exact Eventually.mono hx fun _ hp j ↦ neg_mem (hp j)
  mul_mem' hx hy := by
    simp only [Set.mem_ofPred] at *
    exact (Eventually.and hx hy).mono fun _ hp j ↦ by
      rw [coeff_mul]
      exact sum_mem fun _ _ ↦ mul_mem (hp.1 _) (hp.2 _)

lemma mem_baseRing {x : ℚ⸨X⸩} :
    x ∈ baseRing ↔ ∀ᶠ p in cofinite, ∀ j, x.coeff j ∈ localRat p := Iff.rfl

def Base : Subfield ℚ⸨X⸩ where
  __ := baseRing
  inv_mem' {x} hx := by
    by_cases h : x = 0
    · subst x; rw [inv_zero]; exact baseRing.zero_mem
    apply mem_baseRing.mpr
    filter_upwards [mem_baseRing.mp hx, eventually_localRat (x.coeff x.order)⁻¹] with p hp hp'
    let f := (localRat p).subtype
    obtain ⟨y,hy,e⟩ := (hasOrder_order x).exists_mapHom (f := f) (fun i => ⟨⟨_,hp i⟩,rfl⟩)
    let a : localRat p := ⟨_,hp'⟩
    have unit : IsUnit y := by
      refine hy.isUnit (isUnit_iff_exists_inv.mpr ⟨a,Subtype.ext ?_⟩)
      change f (y.coeff x.order) * (x.coeff x.order)⁻¹ = 1
      rw [← coeff_mapHom,e,mul_inv_cancel₀ (coeff_order_eq_zero.not.mpr h)]
    obtain ⟨z,hz⟩ := unit.exists_right_inv
    have eq : x⁻¹ = mapHom f z := by
      apply mul_left_cancel₀ h
      rw [mul_inv_cancel₀ h, ← e, ← map_mul, hz, map_one]
    rw [eq]
    exact fun i => (z.coeff i).prop


lemma mem_Base {x : ℚ⸨X⸩} : x ∈ Base ↔ ∀ᶠ p in cofinite, ∀ j, x.coeff j ∈ localRat p :=
  Iff.rfl

lemma single_mem_Base (i : ℤ) (a : ℚ) : single i a ∈ Base := by
  apply mem_Base.mpr
  filter_upwards [eventually_localRat a] with p hp j
  rw [coeff_single]
  split
  · exact hp
  · exact zero_mem _

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate

module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Colon

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

public section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

lemma isCartier_prod {s : Finset ι} (h : ∀ i ∈ s, (D i).IsCartier) :
    (∏ i ∈ s, D i).IsCartier := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isCartier_top
  | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma mem_support_prod {s : Finset ι} {x : X} :
    x ∈ (∏ i ∈ s, D i).support ↔ ∃ i ∈ s, x ∈ (D i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact not_false
  | insert i s hi ih => simp [hi, ← ih]; rfl

lemma le_iff_support [IsReduced J.subscheme] : I ≤ J ↔ J.support ≤ I.support := by
  refine ⟨fun h => support_antitone h, fun h => ?_⟩
  calc I ≤ J.subschemeι.ker := by
        rw [← comap_eq_bot_iff, ← support_eq_top_iff, support_comap]
        exact eq_top_iff.mpr fun x _ => h (J.range_subschemeι.le (Set.mem_range_self _))
       _ = J := ker_subschemeι _

lemma vanishingIdeal_support_of_reduced (J : X.IdealSheafData) [IsReduced J.subscheme] :
    vanishingIdeal J.support = J :=
  le_antisymm (le_iff_support.mpr (SetLike.coe_injective (coe_support_vanishingIdeal _)).ge)
    (le_support_iff_le_vanishingIdeal.mp le_rfl)

section Ring
variable {R : Type*} [CommRing R] {A B C : Ideal R}

lemma PrincipalCartier.mul_le_mul_iff (h : PrincipalCartier A) : A * B ≤ A * C ↔ B ≤ C := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [Ideal.span_singleton_mul_le_span_singleton_mul]
  simp [mul_cancel_left_mem_nonZeroDivisors ha,SetLike.le_def]

lemma PrincipalCartier.mul_eq_mul_iff (h : PrincipalCartier A) : A * B = A * C ↔ B = C := by
  rw [le_antisymm_iff,h.mul_le_mul_iff,h.mul_le_mul_iff,← le_antisymm_iff]

lemma PrincipalCartier.of_mul (h : PrincipalCartier A) (hm : PrincipalCartier (A * B)) :
    PrincipalCartier B := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨c,hc,e⟩ := hm
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp (e.ge (Ideal.subset_span rfl))
  have h : PrincipalCartier (Ideal.span {a}) := ⟨a,ha,rfl⟩
  exact ⟨b, (mul_mem_nonZeroDivisors.mp hc).2,
    h.mul_eq_mul_iff.mp (by rw [e, Ideal.span_singleton_mul_span_singleton])⟩

lemma PrincipalCartier.mul_quotBy (h : PrincipalCartier A) (hl : B ≤ A) :
    A * (B.quotBy A) = B := by
  refine le_antisymm (by rw [mul_comm]; exact Ideal.quotBy_mul_le) ?_
  obtain ⟨a,ha,rfl⟩ := h
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp (hl hx)
  exact Ideal.mem_span_singleton_mul.mpr
    ⟨b,Ideal.mem_quotBy_span_singleton.mpr hx,mul_comm _ _⟩

end Ring

lemma IsCartier.mul_le_mul_iff (h : I.IsCartier) : I * J ≤ I * K ↔ J ≤ K := by
  rw [le_iff_stalk, le_iff_stalk (I := J)]
  simp only [stalk_mul, (h.principal _).mul_le_mul_iff]

lemma IsCartier.mul_eq_mul_iff (h : I.IsCartier) : I * J = I * K ↔ J = K := by
  rw [le_antisymm_iff,h.mul_le_mul_iff,h.mul_le_mul_iff,← le_antisymm_iff]

lemma IsCartier.mul_quotBy (h : I.IsCartier) (hl : J ≤ I) :
    I * J.quotBy I = J :=
  ext_stalk fun x => by
    rw [stalk_mul, stalk_quotBy J h.fg]
    exact (h.principal x).mul_quotBy (stalk_mono hl x)

lemma exists_maximal_ge {Z : Closeds X} {x : X} (hx : x ∈ Z) :
    ∃ y : X, x ≤ y ∧ Maximal (· ∈ Z) y := by
  let t := Subtype.val '' irreducibleComponent (⟨x,hx⟩ : Z)
  have ht : IsIrreducible t :=
    isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn
  have g := ht.isGenericPoint_genericPoint_closure
  have hc : closure t ⊆ Z :=
    closure_minimal (by rintro _ ⟨z,-,rfl⟩; exact z.property) Z.isClosed
  refine ⟨_, g.specializes (subset_closure ⟨_,mem_irreducibleComponent,rfl⟩),
    hc g.mem, fun y hy hle => ?_⟩
  have he (z : Z) (hz : z ∈ irreducibleComponent (⟨x,hx⟩ : Z)) :
      z ∈ closure ({⟨y,hy⟩} : Set Z) :=
    specializes_iff_mem_closure.mp ((subtype_specializes_iff ..).mpr
      ((show y ⤳ _ from hle).trans (g.specializes (subset_closure ⟨z,hz,rfl⟩))))
  have hy' := (irreducibleComponent_mem_irreducibleComponents _).2
    isIrreducible_singleton.closure (fun z hz => he z hz) (subset_closure rfl)
  exact g.specializes (subset_closure ⟨_,hy',rfl⟩)

variable [IsLocallyNoetherian X]

lemma IsCartier.of_mul (h : I.IsCartier) (hm : (I * J).IsCartier) :
    J.IsCartier :=
  ⟨J.fg,fun x => (h.principal x).of_mul (by rw [← stalk_mul]; exact hm.principal x)⟩

lemma IsCartier.quotBy_of_le (h : I.IsCartier) (hJ : J.IsCartier) (hl : I ≤ J) :
    (I.quotBy J).IsCartier :=
  hJ.of_mul (by rw [hJ.mul_quotBy hl]; exact h)

lemma IsCartier.of_support_le (h : J.IsCartier) (hs : I.support ≤ J.support)
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine ⟨I.fg, fun x => ?_⟩
  obtain ⟨a,ha⟩ := hp x
  obtain ⟨b,hb,he⟩ := h.exists_stalk x
  have g := stalk_mono (le_support_iff_le_vanishingIdeal.mp hs) x
  rw [vanishingIdeal_support, stalk_radical,ha,he] at g
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (g (Ideal.subset_span rfl))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hn
  exact ⟨a,(mul_mem_nonZeroDivisors.mp (hc.symm ▸ pow_mem hb n)).2,ha⟩

lemma isCartier_of_support [Finite ι] (h : ∀ i, (D i).IsCartier)
    (hs : (I.support : Set X) ⊆ ⋃ i, ((D i).support : Set X))
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  let := Fintype.ofFinite ι
  refine (isCartier_prod (s := Finset.univ) (fun i _ => h i)).of_support_le (fun x hx => ?_) hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
  exact mem_support_prod.mpr ⟨i,Finset.mem_univ i,hi⟩

/-- Family of distinct reduced irreducible Cartier divisors. -/
structure CartierLabels (D : ι → X.IdealSheafData) (η : ι → X) : Prop where
  cartier : ∀ i, (D i).IsCartier
  reduced : ∀ i, IsReduced (D i).subscheme
  generic : ∀ i, IsGenericPoint (η i) (D i).support
  injective : Function.Injective η

namespace CartierLabels
variable {η : ι → X} (h : CartierLabels D η)
include h

omit [IsLocallyNoetherian X] in
lemma maximal (i : ι) : Maximal (· ∈ (D i).support) (η i) :=
  ⟨(h.generic i).mem,fun _ hx _ => (h.generic i).specializes hx⟩

lemma coheight (i : ι) : Order.coheight (η i) = 1 :=
  (h.cartier i).coheight (h.maximal i)

lemma eq_of_mem {x : X} (hx : Order.coheight x = 1) {i : ι} (hi : x ∈ (D i).support) :
    x = η i :=
  have g : x ≤ η i := (h.generic i).specializes hi
  ((show η i ⤳ x from g).antisymm ((((h.cartier i).maximal_iff hi).mpr hx).2 (h.maximal i).1 g)).eq.symm

lemma colength [DecidableEq ι] (i j : ι) : (D i).colength (η j) = if i = j then 1 else 0 := by
  split
  · subst j
    have := h.reduced i
    exact colength_eq_one (h.maximal i)
  · rename_i ne
    exact colength_eq_zero.mpr fun hi => ne (h.injective (h.eq_of_mem (h.coheight j) hi).symm)

variable [Fintype ι]

lemma colength_prod_pow (u : ι → ℕ) (j : ι) :
    (∏ i, D i ^ u i).colength (η j) = u j := by
  classical
  rw [colength_prod (fun i => (h.cartier i).pow (u i))]
  simp [fun i => (h.cartier i).colength_pow,h.colength]

lemma le_prod_pow_iff (u : ι → ℕ) :
    I ≤ ∏ i, D i ^ u i ↔ ∀ i, (u i : ℕ∞) ≤ I.colength (η i) := by
  classical
  refine ⟨fun he i => (h.colength_prod_pow u i).ge.trans (colength_anti he _), ?_⟩
  induction he : ∑ i, u i using Nat.strong_induction_on generalizing I u with
  | h n ih =>
    intro hu
    by_cases h0 : ∀ i, u i = 0
    · simp only [h0,pow_zero,Finset.prod_const_one]; exact le_top
    obtain ⟨i,hi⟩ := not_forall.mp h0
    have hp := Nat.pos_of_ne_zero hi
    have hx : η i ∈ I.support := colength_pos.mp (lt_of_lt_of_le (by exact_mod_cast hp) (hu i))
    have hle : I ≤ D i := by
      have := h.reduced i
      exact le_iff_support.mpr fun y hy => ((h.generic i).specializes hy).mem_closed
        I.support.isClosed hx
    let J := I.quotBy (D i)
    have eq : D i * J = I := (h.cartier i).mul_quotBy hle
    let δ (j) : ℕ := if i = j then 1 else 0
    let v j := u j - δ j
    have e : u = fun j => δ j + v j := by
      funext j
      simp only [v,δ]
      split
      · subst j; omega
      · simp
    have hsum : ∑ j, v j < n := by
      rw [← he,e,Finset.sum_add_distrib]
      simp [δ]
    have hpδ : ∏ j, D j ^ δ j = D i := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by rw [show δ j = 0 from ite_eq_right (Ne.symm hj),pow_zero])]
      rw [show δ i = 1 from ite_eq_left rfl,pow_one]
    rw [e, ← eq]
    simp only [pow_add,Finset.prod_mul_distrib,hpδ,(h.cartier i).mul_le_mul_iff]
    refine ih _ hsum v rfl (fun j => (ENat.add_le_add_iff_left (k := δ j) (by simp)).mp ?_)
    have hj := hu j
    rw [e,Nat.cast_add,← eq,(h.cartier i).colength_mul,h.colength] at hj
    simpa [δ] using hj

lemma eq_prod_pow_iff (u : ι → ℕ) (hI : I.IsCartier)
    (hs : (I.support : Set X) ⊆ ⋃ i, ((D i).support : Set X)) :
    I = ∏ i, D i ^ u i ↔ ∀ i, (u i : ℕ∞) = I.colength (η i) := by
  refine ⟨fun he i => by rw [he,h.colength_prod_pow], fun hu => ?_⟩
  let B := ∏ i, D i ^ u i
  have hB : B.IsCartier := isCartier_prod fun i _ => (h.cartier i).pow (u i)
  have hle : I ≤ B := (h.le_prod_pow_iff u).mpr (fun i => (hu i).le)
  let C := I.quotBy B
  have eq : B * C = I := hB.mul_quotBy hle
  have hC : C.IsCartier := hI.quotBy_of_le hB hle
  have top : C = 1 := by
    apply (support_eq_bot_iff _).mp
    refine le_bot_iff.mp (fun x hx => ?_)
    obtain ⟨y, _, hy⟩ := exists_maximal_ge hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs (show y ∈ I.support by
      rw [← eq,support_mul]; exact Or.inr hy.1))
    have e := hu i
    rw [← eq,hB.colength_mul,h.colength_prod_pow,← h.eq_of_mem (hC.coheight hy) hi] at e
    exact False.elim (by
      have hc := colength_pos.mpr hy.1
      simpa [hc.ne'] using e.symm)
  exact eq.symm.trans (by rw [top, mul_one])

lemma decompose (hI : I.IsCartier)
    (hs : (I.support : Set X) ⊆ ⋃ i, ((D i).support : Set X)) :
    I = ∏ i, D i ^ (I.colength (η i)).toNat :=
  (h.eq_prod_pow_iff _ hI hs).mpr (fun i =>
    ENat.natCast_toNat (hI.colength_lt_top (h.coheight i)).ne)

lemma exists_decomposition (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a})
    (hs : (I.support : Set X) = ⋃ i, ((D i).support : Set X)) :
    ∃ u : ι → ℕ, (∀ i, 0 < u i) ∧ I = ∏ i, D i ^ u i := by
  have hI := isCartier_of_support h.cartier hs.le hp
  refine ⟨_, fun i => ?_, h.decompose hI hs.le⟩
  rw [← Nat.cast_pos (α := ℕ∞), ENat.natCast_toNat (hI.colength_lt_top (h.coheight i)).ne,
    colength_pos]
  exact hs.ge (Set.mem_iUnion.mpr ⟨i,(h.maximal i).1⟩)

end CartierLabels

end AlgebraicGeometry.Scheme.IdealSheafData

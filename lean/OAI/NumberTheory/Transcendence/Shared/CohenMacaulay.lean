module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
public import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Regular.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared

open RingTheory IsLocalRing Function
open scoped Pointwise nonZeroDivisors

/-- Cohen–Macaulay condition, for Noetherian local rings. -/
def CohenMacaulay (A : Type*) [CommRing A] : Prop :=
  ∃ l : List A, Sequence.IsRegular A l ∧ l.length = ringKrullDim A

namespace CohenMacaulay

variable {A B : Type*} [CommRing A] [CommRing B]

lemma equiv (h : CohenMacaulay A) (e : A ≃+* B) : CohenMacaulay B := by
  obtain ⟨l, hl, hd⟩ := h
  refine ⟨l.map e, ?_, by rw [List.length_map, hd, ringKrullDim_eq_of_ringEquiv e]⟩
  exact (e.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun _ _ _ => map_mul e _ _))).mp hl

lemma regular_mem {x : A} : IsSMulRegular A x ↔ x ∈ A⁰ :=
  isLeftRegular_iff_isRegular.trans isRegular_iff_mem_nonZeroDivisors

lemma seq_algebra (B : Type*) [CommRing B] [Algebra A B] (l : List A) :
    Sequence.IsRegular B (l.map (algebraMap A B)) ↔ Sequence.IsRegular B l :=
  (AddEquiv.refl B).isRegular_congr (List.forall₂_map_left_iff.mpr
    (List.forall₂_same.mpr fun x _ => algebraMap_smul B x))

lemma seq_quot (x : A) (l : List A) :
    Sequence.IsRegular (QuotSMulTop x A) l ↔
      Sequence.IsRegular (A ⧸ Ideal.span {x}) (l.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
  rw [← Ideal.Quotient.algebraMap_eq, seq_algebra]
  have h : x • (⊤ : Ideal A) = Ideal.span {x} := by rw [← Submodule.ideal_span_singleton_smul]; simp
  exact (Submodule.quotEquivOfEq _ _ h).isRegular_congr _

lemma cons (x : A) (l : List A) :
    Sequence.IsRegular A (x :: l) ↔ x ∈ A⁰ ∧
      Sequence.IsRegular (A ⧸ Ideal.span {x}) (l.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
  rw [Sequence.isRegular_cons_iff, regular_mem, seq_quot]

lemma ofList_ne_top {l : List A} (h : Sequence.IsRegular A l) : Ideal.ofList l ≠ ⊤ := by
  simpa using h.top_ne_smul.symm

variable [IsLocalRing A]

lemma of_zero (hd : ringKrullDim A = 0) : CohenMacaulay A :=
  ⟨[], .nil .., by simp [hd]⟩

lemma singleton_local {x : A} (hx : x ∈ maximalIdeal A) :
    IsLocalRing (A ⧸ Ideal.span {x}) :=
  quotient_of_ne_top _ (ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    ((Ideal.span_singleton_le_iff_mem _).mpr hx))

variable [IsNoetherianRing A]

lemma singleton_dim {x : A} (hx : x ∈ maximalIdeal A) (hr : x ∈ A⁰) :
    ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hr hx

lemma of_quotient_singleton {x : A} (hx : x ∈ maximalIdeal A) (hr : x ∈ A⁰)
    (h : CohenMacaulay (A ⧸ Ideal.span {x})) : CohenMacaulay A := by
  obtain ⟨l,hl,hd⟩ := h
  obtain ⟨l,rfl⟩ := Ideal.Quotient.mk_surjective.list_map l
  rw [List.length_map] at hd
  exact ⟨x :: l, (cons ..).mpr ⟨hr,hl⟩, by rw [List.length_cons, Nat.cast_succ, hd, singleton_dim hx hr]⟩

open CategoryTheory Abelian Limits in
-- Use Rees' theorem, with the same short-exact-sequence argument as in Mathlib.
theorem quotient_singleton (h : CohenMacaulay A) {x : A}
    (hx : x ∈ maximalIdeal A) (hr : x ∈ A⁰) :
    CohenMacaulay (A ⧸ Ideal.span {x}) := by
  obtain ⟨l,hl,hd⟩ := h
  let m := maximalIdeal A
  let k := ModuleCat.of A (A ⧸ m)
  have hs : Module.support A k = PrimeSpectrum.zeroLocus m := by
    change Module.support A (A ⧸ m) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  let M := ModuleCat.of A A
  have van := ModuleCat.subsingleton_ext_of_exists_isRegular m k hs.subset M
    (show m • (⊤ : Ideal A) < ⊤ by simpa using (show m < ⊤ from Ideal.IsPrime.ne_top'.lt_top))
    l (fun r hr => le_maximalIdeal (ofList_ne_top hl) (Ideal.subset_span hr)) hl
  let N := ModuleCat.of A (QuotSMulTop x A)
  have hvan (i : ℕ) (hi : i < l.length - 1) : Subsingleton (Ext k N i) := by
    have seq := (show IsSMulRegular M x from regular_mem.mpr hr).smulShortComplex_shortExact
    have z0 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (van i (by omega))
    have z1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (van (i+1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <|
      ShortComplex.Exact.isZero_of_both_zeros (Ext.covariant_sequence_exact₃' k seq i (i+1) rfl)
        (z0.eq_zero_of_src _) (z1.eq_zero_of_tgt _)
  have : Nontrivial N := nontrivial_quotSMulTop_of_mem_maximalIdeal A hx
  obtain ⟨t,ht,-,reg⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext m _ N
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm.lt_top k hs hvan
  refine ⟨_, (seq_quot x t).mp reg, ?_⟩
  have := singleton_local hx
  have hp : 1 ≤ l.length := by
    rw [← Nat.cast_le (α := WithBot ℕ∞), hd, ← singleton_dim hx hr, Nat.cast_one]
    exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  rw [List.length_map, ht, ← ENat.WithBot.add_one_cancel, singleton_dim hx hr,
    ← Nat.cast_add_one, Nat.sub_add_cancel hp, hd]

theorem of_regular (R : Type*) [CommRing R] [IsRegularLocalRing R] : CohenMacaulay R := by
  induction hd : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h d ih =>
    by_cases hf : IsField R
    · exact of_zero (ringKrullDim_eq_zero_of_isField hf)
    obtain ⟨x,hx,ht,-⟩ := IsRegularLocalRing.exists_parameter R hf
    have := IsRegularLocalRing.quotient_singleton hx ht
    have := IsRegularLocalRing.isDomain R
    rw [embeddingDim_quotient_singleton x hx ht] at hd
    have hn : x ≠ 0 := by rintro rfl; exact ht (Ideal.zero_mem _)
    exact of_quotient_singleton hx (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
      (ih _ (hd ▸ Nat.lt_add_of_pos_left Nat.one_pos) _ rfl)

omit [IsNoetherianRing A] [IsLocalRing A] in
private lemma cancel_ann {x z : A} (hx : x ∈ A⁰) {I : Ideal A}
    (hz : x * z ∈ I.annihilator) : z ∈ I.annihilator :=
  Submodule.mem_annihilator.mpr fun a ha => hx.1 _ (by
    rw [smul_eq_mul, ← mul_assoc]; exact Submodule.mem_annihilator.mp hz a ha)

/-- Ideals of high codimension relative to depth have zero annihilator. -/
lemma annihilator_eq_bot {l : List A} (hl : Sequence.IsRegular A l) {I : Ideal A}
    (hd : ringKrullDim (A ⧸ I) < l.length) : I.annihilator = ⊥ := by
  induction n : l.length generalizing A with
  | zero =>
    have : I = ⊤ := by
      by_contra hi
      have := Ideal.Quotient.nontrivial_iff.mpr hi
      rw [n, Nat.cast_zero] at hd
      exact hd.not_ge ringKrullDim_nonneg_of_nontrivial
    rw [this, Submodule.annihilator_top, Module.annihilator_eq_bot]
    infer_instance
  | succ n ih =>
    obtain -|⟨x,l⟩ := l
    · simp at n
    obtain ⟨hr,hl'⟩ := (cons ..).mp hl
    have hx := le_maximalIdeal (ofList_ne_top hl) (Ideal.subset_span List.mem_cons_self)
    have := singleton_local hx
    let q := Ideal.Quotient.mk (Ideal.span {x})
    -- Saturate I so that x stays regular modulo it.
    let J := I.annihilator.annihilator
    have le : I ≤ J := fun a ha => Submodule.mem_annihilator.mpr fun z hz =>
      (mul_comm a z).trans (Submodule.mem_annihilator.mp hz a ha)
    have reg : Ideal.Quotient.mk J x ∈ (A ⧸ J)⁰ := by
      refine mem_nonZeroDivisors_iff_left.mpr ?_
      intro z
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
      exact cancel_ann hr
    have zero : (J.map q).annihilator = ⊥ := by
      refine ih hl' ?_ (by simpa using n)
      by_contra! ge
      apply hd.not_ge
      rw [List.length_cons, Nat.cast_succ]
      rw [List.length_map, (DoubleQuot.quotQuotEquivComm ..).ringKrullDim] at ge
      refine (add_le_add_left ge 1).trans ((ringKrullDim_succ_le_of_surjective _
        Ideal.Quotient.mk_surjective reg ?_).trans
        (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective le)))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton x)))
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _
      (Ideal.fg_of_isNoetherianRing _) _ (maximalIdeal_le_jacobson _)
    intro z hz
    have : q z ∈ (J.map q).annihilator := by
      refine Submodule.mem_annihilator.mpr fun a ha => ?_
      obtain ⟨a,ha',rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp ha
      rw [smul_eq_mul, mul_comm, ← map_mul,
        show a * z = 0 from Submodule.mem_annihilator.mp ha' z hz, map_zero]
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (zero.le this))
    exact Ideal.mul_mem_mul hx (cancel_ann hr hz)

lemma exists_regular_mem (h : CohenMacaulay A) {I : Ideal A}
    (hd : ringKrullDim (A ⧸ I) < ringKrullDim A) :
    ∃ x ∈ I, x ∈ A⁰ := by
  obtain ⟨l,hl,hld⟩ := h
  have zero := annihilator_eq_bot hl (hld.symm ▸ hd)
  simp_rw [← regular_mem, ← Ideal.annihilator_quotient (I := I)]
  apply IsSMulRegular.subsingleton_linearMap_iff.mp
  refine subsingleton_of_forall_eq 0 (fun f => LinearMap.ext fun z => ?_)
  refine zero.le (Submodule.mem_annihilator.mpr fun a ha => ?_)
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← f.map_smul, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul, map_zero]

lemma regular_mem_of_dim (h : CohenMacaulay A) {x : A}
    (hd : ringKrullDim (A ⧸ Ideal.span {x}) < ringKrullDim A) : x ∈ A⁰ := by
  obtain ⟨y,hy,hr⟩ := h.exists_regular_mem hd
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
  exact (mul_mem_nonZeroDivisors.mp hr).1

omit [IsNoetherianRing A] [IsLocalRing A] in
lemma spanFinrank_ofList_le (l : List A) : (Ideal.ofList l).spanFinrank ≤ l.length := by
  classical
  rw [Ideal.ofList, show {x | x ∈ l} = (l.toFinset : Set A) by ext; simp]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite l.toFinset.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le l)

lemma dim_le {I : Ideal A} (hne : I ≠ ⊤) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ I) + I.spanFinrank :=
  ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank _
    ((le_maximalIdeal hne).trans (ringJacobson_eq_maximalIdeal A).ge)

lemma regular (h : CohenMacaulay A) {l : List A} (hne : Ideal.ofList l ≠ ⊤)
    (hd : ringKrullDim (A ⧸ Ideal.ofList l) + l.length ≤ ringKrullDim A) :
    Sequence.IsRegular A l ∧ CohenMacaulay (A ⧸ Ideal.ofList l) := by
  induction n : l.length generalizing A with
  | zero =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp n
    rw [Ideal.ofList_nil]
    exact ⟨.nil .., h.equiv (RingEquiv.quotientBot A).symm⟩
  | succ n ih =>
    obtain - | ⟨x,l⟩ := l
    · simp at n
    have hx := le_maximalIdeal hne (Ideal.subset_span List.mem_cons_self)
    let I := Ideal.span ({x} : Set A)
    let t := l.map (Ideal.Quotient.mk I)
    have : IsLocalRing (A ⧸ I) := singleton_local hx
    let e : ((A ⧸ I) ⧸ Ideal.ofList t) ≃+* A ⧸ Ideal.ofList (x::l) := by
      rw [Ideal.ofList_cons, ← Ideal.map_ofList]
      exact DoubleQuot.quotQuotEquivQuotSup _ _
    have := Ideal.Quotient.nontrivial_iff.mpr hne
    have ht := Ideal.Quotient.nontrivial_iff.mp e.surjective.nontrivial
    rw [← e.ringKrullDim, List.length_cons, Nat.cast_succ, ← add_assoc] at hd
    have hr : x ∈ A⁰ := by
      apply h.regular_mem_of_dim
      obtain ⟨s,-,hs⟩ := h
      rw [← hs, ← ENat.WithBot.add_one_le_natCast_iff, hs]
      exact (add_le_add_left ((dim_le ht).trans (add_le_add_right (Nat.cast_le.mpr
        (show (Ideal.ofList t).spanFinrank ≤ l.length from
          (spanFinrank_ofList_le t).trans (List.length_map ..).le)) _)) 1).trans hd
    rw [← singleton_dim hx hr, ENat.WithBot.add_le_add_one_right_iff] at hd
    obtain ⟨reg,cm⟩ := ih (h.quotient_singleton hx hr) ht
      (by rw [List.length_map]; exact hd) (by simpa [t] using n)
    exact ⟨(cons ..).mpr ⟨hr,reg⟩, cm.equiv e⟩

omit [IsLocalRing A] in
lemma exists_ofList (I : Ideal A) : ∃ l, Ideal.ofList l = I ∧ l.length = I.spanFinrank := by
  have h : Submodule.FG I := I.fg_of_isNoetherianRing
  refine ⟨h.finite_generators.toFinset.toList, ?_, ?_⟩
  · rw [Ideal.ofList, show {x | x ∈ h.finite_generators.toFinset.toList} = I.generators by ext; simp]
    exact I.span_generators
  rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ h.finite_generators, h.generators_ncard]

lemma quotient (h : CohenMacaulay A) {I : Ideal A} (hne : I ≠ ⊤)
    (hd : ringKrullDim (A ⧸ I) + I.spanFinrank ≤ ringKrullDim A) :
    CohenMacaulay (A ⧸ I) := by
  obtain ⟨l,rfl,hl⟩ := exists_ofList I
  exact (h.regular hne (by rwa [hl])).2

lemma exists_regular (h : CohenMacaulay A) {I : Ideal A} (hne : I ≠ ⊤)
    {n : ℕ} (hd : ringKrullDim (A ⧸ I) + n ≤ ringKrullDim A) :
    ∃ l : List A, Sequence.IsRegular A l ∧ Ideal.ofList l ≤ I ∧ l.length = n := by
  induction n generalizing A with
  | zero => exact ⟨[], .nil .., by simp, rfl⟩
  | succ n ih =>
    have : ringKrullDim (A ⧸ I) < ringKrullDim A := by
      obtain ⟨s,-,hs⟩ := h
      rw [← hs, ← ENat.WithBot.add_one_le_natCast_iff, hs]
      exact (add_le_add_right (show (1 : WithBot ℕ∞) ≤ n.succ by exact_mod_cast Nat.succ_pos n) _).trans hd
    obtain ⟨x,hx,hr⟩ := h.exists_regular_mem this
    have hm := le_maximalIdeal hne hx
    have := singleton_local hm
    have le := (Ideal.span_singleton_le_iff_mem _).mpr hx
    let e := DoubleQuot.quotQuotEquivQuotOfLE le
    have := Ideal.Quotient.nontrivial_iff.mpr hne
    rw [← e.ringKrullDim, ← singleton_dim hm hr, Nat.cast_succ,
      ← add_assoc, ENat.WithBot.add_le_add_one_right_iff] at hd
    obtain ⟨l,hl,hI,len⟩ := ih (h.quotient_singleton hm hr)
      (Ideal.Quotient.nontrivial_iff.mp e.surjective.nontrivial) hd
    obtain ⟨l,rfl⟩ := Ideal.Quotient.mk_surjective.list_map l
    refine ⟨_, (cons ..).mpr ⟨hr,hl⟩, ?_, by simpa using len⟩
    rw [← Ideal.map_ofList, Ideal.map_le_iff_le_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr le] at hI
    exact Ideal.ofList_cons x l ▸ sup_le le hI

omit [IsNoetherianRing A] [IsLocalRing A] in
lemma coheight_dim (p : PrimeSpectrum A) :
    ringKrullDim (A ⧸ p.asIdeal) = Order.coheight p := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  rfl

omit [IsNoetherianRing A] [IsLocalRing A] in
lemma dim_height_le (p : Ideal A) [p.IsPrime] :
    ringKrullDim (A ⧸ p) + p.height ≤ ringKrullDim A := by
  let p' : PrimeSpectrum A := ⟨p,inferInstance⟩
  have : Nonempty (PrimeSpectrum A) := ⟨p'⟩
  rw [show p = p'.asIdeal from rfl, coheight_dim, p'.height_eq_orderHeight, add_comm, ← WithBot.coe_add,
    ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
  exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p'

omit [IsNoetherianRing A] [IsLocalRing A] in
lemma map_flat [Algebra A B] [Module.Flat A B] {l : List A}
    (h : Sequence.IsRegular A l) (hne : (Ideal.ofList l).map (algebraMap A B) ≠ ⊤) :
    Sequence.IsRegular B (l.map (algebraMap A B)) := by
  constructor
  · exact h.of_flat
  · rwa [← Ideal.map_ofList, smul_eq_mul, Ideal.mul_top, ne_comm]

lemma length_le_dim {l : List A} (h : Sequence.IsRegular A l) :
    l.length ≤ ringKrullDim A := by
  have := Ideal.Quotient.nontrivial_iff.mpr (ofList_ne_top h)
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l h]
  exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial

lemma localization (h : CohenMacaulay A) (p : Ideal A) [p.IsPrime] :
    CohenMacaulay (Localization.AtPrime p) ∧ ringKrullDim (A ⧸ p) + p.height = ringKrullDim A := by
  have aux (n : ℕ) (hd : ringKrullDim (A ⧸ p) + n ≤ ringKrullDim A) :
      ∃ l : List (Localization.AtPrime p), Sequence.IsRegular (Localization.AtPrime p) l ∧ l.length = n := by
    obtain ⟨l,hl,hle,rfl⟩ := h.exists_regular Ideal.IsPrime.ne_top' hd
    refine ⟨_, map_flat hl (ne_top_of_le_ne_top ?_ (Ideal.map_mono hle)), List.length_map ..⟩
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.IsPrime.ne_top'
  have height := IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp p.height_ne_top_of_isPrime
  rw [← hn, WithBot.coe_natCast] at height
  have hdim := dim_height_le p
  rw [← hn, WithBot.coe_natCast] at hdim ⊢
  constructor
  · obtain ⟨l,hl,rfl⟩ := aux n hdim
    exact ⟨l,hl,height.symm⟩
  · by_contra ne
    obtain ⟨s,-,hs⟩ := h
    obtain ⟨l,hl,hln⟩ := aux (n+1) (by
      rw [Nat.cast_add_one, ← add_assoc, ← hs, ENat.WithBot.add_one_le_natCast_iff, hs]
      exact lt_of_le_of_ne hdim ne)
    have := length_le_dim hl
    rw [hln, height, Nat.cast_le] at this
    omega

omit [IsNoetherianRing A] in
lemma of_flat_equal_dim (h : CohenMacaulay A) [IsLocalRing B] [Algebra A B] [Module.Flat A B]
    [IsLocalHom (algebraMap A B)] (hd : ringKrullDim A = ringKrullDim B) :
    CohenMacaulay B := by
  obtain ⟨l,hl,hld⟩ := h
  exact ⟨_, map_flat hl (ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    ((Ideal.map_mono (le_maximalIdeal (ofList_ne_top hl))).trans (map_maximalIdeal_le _))),
    by rw [List.length_map, hld, hd]⟩

end CohenMacaulay

end OAI.NumberTheory.Transcendence.Shared

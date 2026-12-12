module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lead
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# The independence induction

Here the triangular test, the arithmetic transfer, and the
Hoffman spanning argument meet.

At weight n:

* We first produce triangular test elements for Lyndon words,
  using the preceding weights (including detection to control
  the lift through the last two layers).
* Hence we have enough translations to prove independence of
  Lyndon coordinates through weight n.
* Hence by counting and spanning we have polynomial expressions
  in those coordinates. Transferring those rational identities gives
  detection at weight n, completing the induction.

Finally we repeat the independence step replacing Lyndon coordinates
in the single-three sector with ordinary zeta coordinates. We obtain
movement in depth one by using the polynomial expressions (to see
nonconstancy), complex conjugation, and a separation of weights.
Meanwhile the tests in the multiple-three sector can be lifted even
under the extra constraint of no depth-one movement at the weight
in question. This gives the requisite translations again.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves
namespace Actor

open MvPolynomial

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {I : Type*} {n : ℕ}

private theorem release [DecidableEq I] (p : MvPolynomial I ℚ) (x : I → ℂ) (i : I) (z : ℂ)
    (h : {t | aeval (Function.update x i t) p = z}.Infinite) :
    aeval x p = z := by
  let y := Function.update (fun j => Polynomial.C (x j)) i Polynomial.X
  have ev (t : ℂ) : (aeval y p).eval t = aeval (Function.update x i t) p := by
    let F : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval t).restrictScalars ℚ
    change F (aeval y p) = _
    rw [comp_aeval_apply]
    have : (fun j => F (y j)) = Function.update x i t := by
      funext j
      by_cases hj : j = i
      · subst j; simp [y,F]
      · simp [y,F,hj]
    rw [this]
  have e : aeval y p = Polynomial.C z := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [ev,Polynomial.eval_C]
  have := ev (x i)
  rwa [e,Polynomial.eval_C,Function.update_eq_self,eq_comm] at this

/-- Freedom to vary this coordinate with earlier or simultaneous
coordinates fixed. -/
def Rich (L : Ly → List Bool) (l : Ly) : Prop :=
  ∀ s, {z | ∃ t, a.Z t (L l) = z ∧
    ∀ j, degLy j ≤ degLy l → j ≠ l → a.Z t (L j) = a.Z s (L j)}.Infinite

variable {L : Ly → List Bool}

/-- Density by releasing coordinates of a polynomial in decreasing
order of weight. -/
theorem constant_all (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i))
    (p : MvPolynomial I ℚ) (z : ℂ)
    (h : ∀ s : Γ, aeval (fun i => a.Z s (L (π i))) p = z)
    (x : I → ℂ) :
    aeval x p = z := by
  classical
  let Forced (S : Finset I) : Prop :=
    ∀ (y : I → ℂ) (s : Γ), (∀ i ∈ S, y i = a.Z s (L (π i))) → aeval y p = z
  suffices ∀ S, Forced S → aeval x p = z by
    apply this p.vars
    intro y s hs
    rw [← h s]
    exact eval₂Hom_congr' rfl (fun i hi _ => hs i hi) rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hf
    rcases S.eq_empty_or_nonempty with e|he
    · exact hf x 1 (by simp [e])
    obtain ⟨i,hiS,hm⟩ := S.exists_max_image (degLy ∘ π) he
    apply ih (S.erase i) (Finset.erase_ssubset hiS)
    intro y s hs
    apply release p y i
    refine (hr i s).mono ?_
    rintro u ⟨t,rfl,ht⟩
    refine hf _ t fun j hj => ?_
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, hs j (Finset.mem_erase.mpr ⟨e,hj⟩),
        ht (π j) (hm j hj) (hi.ne e)]

/-- Density and transfer give numerical independence. -/
theorem independent (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i)) :
    AlgebraicIndependent ℚ (fun i => A (L (π i))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have h (s : Γ) : aeval (fun i => a.Z s (L (π i))) p = 0 := by
    have e := a.transfer_point s (rename (fun i => some (L (π i))) p)
    rw [aeval_rename,aeval_rename] at e
    exact e hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← aeval_eq_eval]
  let F := Algebra.ofId ℚ ℂ
  apply (show Function.Injective F from F.injective)
  rw [comp_aeval_apply,map_zero]
  exact a.constant_all π hi hr p 0 h _

theorem transfer_value (s : Γ) (v : I → List Bool) (p : MvPolynomial I ℚ)
    (w : List Bool) (h : A w = aeval (fun i => A (v i)) p) :
    a.Z s w = aeval (fun i => a.Z s (v i)) p := by
  have e := a.transfer_point s (X (some w) - rename (fun i => some (v i)) p)
  simp only [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
  exact e h

/-- A value in the span of positive-weight monomials has an
expression without constant term. -/
theorem exists_poly {E : Type*} [Field E] [Algebra E ℂ] {z : ℂ}
    {g : I → ℂ} {d : I → ℕ} (hn : n ≠ 0)
    (hz : z ∈ Submodule.span E (Set.range (fun b : Exponents d n => Hoffman.monomial g b.1))) :
    ∃ p : MvPolynomial I E, z = aeval g p ∧ constantCoeff p = 0 := by
  classical
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,hb⟩,rfl⟩ := hx
    have hne : b ≠ 0 := by rintro rfl; exact hn (by simpa using hb.symm)
    exact ⟨MvPolynomial.monomial b 1, by simp [aeval_monomial,Hoffman.monomial],
      by rw [constantCoeff_monomial,ite_eq_right hne]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,rfl,hp⟩ := ih
    obtain ⟨q,rfl,hq⟩ := jh
    exact ⟨p+q,by simp [hp,hq]⟩
  | smul k x _ ih =>
    obtain ⟨p,rfl,hp⟩ := ih
    exact ⟨C k * p,by simp [hp,Algebra.smul_def]⟩

abbrev Through (n : ℕ) := {l // degLy l ≤ n}

/-- Key consequence of spanning: as soon as the Lyndon coordinates
are free through weight n, all weight n coordinates are polynomial
expressions in them. -/
theorem expression (hn : n ≠ 0)
    (len : ∀ l, (L l).length = degLy l) (hr : ∀ i : Through n, a.Rich L i.1)
    {w : List Bool} (h : w.length = n) :
    ∃ p : MvPolynomial (Through n) ℚ,
      (∀ s, a.Z s w = aeval (fun i => a.Z s (L i.1)) p) ∧ constantCoeff p = 0 := by
  let g (i : Through n) := A (L i.1)
  have hg (i) : g i ∈ hoffSpan ℚ (degLy i.1) := by
    rw [← a.kz.spanning ℚ]
    exact coeff_mem (len _)
  have eq := span_monomials (a.kz.hoffSpans ℚ).toHoffMul n hg
    (a.independent Subtype.val Subtype.val_injective hr) Subtype.val (fun _ => rfl)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  rw [← a.kz.spanning ℚ] at eq
  obtain ⟨p,hp,hc⟩ := exists_poly hn (eq.le (coeff_mem h))
  exact ⟨p,fun s => a.transfer_value s (fun i : Through n => L i.1) p w hp,hc⟩

theorem detection (hn : n ≠ 0) (hr : ∀ i : Through n, a.Rich ordinary i.1) :
    a.Detection n := by
  intro s hs he
  have zero (i : Through n) : a.delta s (ordinary i.1) = 0 := by
    rcases i.2.lt_or_eq with h|h
    · exact hs.ord _ (by rwa [ordinary_length])
    · exact he _ h
  have same : (fun i : Through n => a.Z s (ordinary i.1)) = fun i => a.Z 1 (ordinary i.1) := by
    funext i
    rw [Z_one,← sub_eq_zero,
      a.displacement hs.ord ((ordinary_length _).trans_le i.2),zero,
      map_zero,mul_zero]
  refine ⟨hs.ker,next hs.ord ?_⟩
  intro w hw
  apply a.delta_zero hs.ord hw.le
  obtain ⟨p,hp,-⟩ := a.expression hn ordinary_length hr hw
  calc
    a.Z s w = a.Z 1 w := by rw [hp s,same,← hp 1]
    _ = A w := by rw [Z_one]

theorem two_unique {l : Ly} (h : degLy l ≤ 2) : l = twoLetter := by
  by_contra hne
  exact Nat.not_lt.mpr h (ge_three l.2 (fun e => hne (Subtype.ext e)))

theorem rich_two (h : L twoLetter = [false,true]) : a.Rich L twoLetter := by
  let f (k : ℕ) := a.Z (a.g^k) (L twoLetter)
  have hi : Function.Injective f := by
    intro k m he
    simp only [f,h,Z_xy,map_pow,a.χ_g,map_ofNat,mul_pow,
      div_left_inj' (by norm_num : (24:ℂ) ≠ 0)] at he
    replace he := mul_right_cancel₀ (pow_ne_zero _ period_ne) he
    rw [pow_right_comm, pow_right_comm (5:ℂ) m] at he
    have he' : ((5:ℕ)^2)^k = ((5:ℕ)^2)^m := by exact_mod_cast he
    exact (pow_right_strictMono₀ (by decide)).injective he'
  intro s
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨_,rfl,fun j hj ne => (ne (two_unique hj)).elim⟩

theorem rich_shift {l : Ly} (len : ∀ j, (L j).length = degLy j)
    {s : Γ} (hs : a.IA (degLy l) s)
    (hne : a.delta s (L l) ≠ 0)
    (hz : ∀ j, degLy j = degLy l → j ≠ l → a.delta s (L j) = 0) :
    a.Rich L l := by
  intro t
  let f (k : ℕ) := a.Z (s^k * t) (L l)
  have hi : Function.Injective f := by
    intro k m h
    unfold f at h
    rw [(hs.pow k).translate_Z t (len l).le,(hs.pow m).translate_Z t (len l).le,
        add_right_inj, mul_right_inj' (pow_ne_zero _ period_ne),
        hs.pow_apply k (len l).le,hs.pow_apply m (len l).le] at h
    exact_mod_cast mul_right_cancel₀ hne (a.injective h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨_,rfl,fun j hj hjl => ?_⟩
  rcases hj.lt_or_eq with lt|eq
  · exact (hs.pow k).fixed t ((len j).trans_lt lt)
  · have hw := ((len j).trans eq).le
    rw [(hs.pow k).translate_Z t hw,hs.pow_apply k hw,hz j eq hjl]
    simp

theorem ordinary_step (l : Ly) (ht : 3 ≤ degLy l → a.Tests (degLy l)) :
    a.Rich ordinary l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two rfl
  obtain ⟨s,hs,he⟩ := (ht h).lift h (fun j => if j = l then 1 else 0)
  exact a.rich_shift ordinary_length hs (by simp [he l rfl])
    (fun j hj hne => by rw [he j hj,ite_eq_right hne])

/-- Main induction. -/
theorem layer (n : ℕ) (hn : 3 ≤ n) : a.Tests n ∧ a.Detection n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht : a.Tests n := tests_step hn (fun d hd hdn => ih d hdn hd)
    refine ⟨ht, a.detection (by omega) (fun i => a.ordinary_step i.1 (fun hi => ?_))⟩
    rcases i.2.lt_or_eq with h|h
    · exact (ih _ h hi).1
    · rwa [h]

theorem ordinary_rich (l : Ly) : a.Rich ordinary l :=
  a.ordinary_step l fun h => (a.layer _ h).1

include a in
/-- Independence for unmodified Lyndon coordinates. -/
theorem ordinary_independent :
    AlgebraicIndependent ℚ (fun l => A (ordinary l)) :=
  a.independent id Function.injective_id a.ordinary_rich

/-! ## The modified family -/

theorem exists_move {w : List Bool} (hw : w.length ≠ 0) (hne : A w ≠ 0) :
    ∃ s, a.move w s ≠ 0 := by
  by_contra! hf
  obtain ⟨p,hp,hc⟩ := a.expression hw ordinary_length (fun i => a.ordinary_rich _) rfl
  have h (s : Γ) : aeval (fun i => a.Z s (ordinary i.1)) p = A w :=
    (hp s).symm.trans (sub_eq_zero.mp (hf s))
  have := a.constant_all Subtype.val Subtype.val_injective (fun i => a.ordinary_rich _)
    p (A w) h 0
  rw [aeval_eq_constantCoeff_of_vars (by intros; rfl),hc,map_zero] at this
  exact hne this.symm

private theorem not_several {l : Ly} (h : ¬Several l) (hl : 3 ≤ degLy l) :
    ∃ k, l = oneThree k := by
  rcases l.2.cases with he|⟨k,he⟩|he
  · simp [degLy,he] at hl
  · exact ⟨k,Subtype.ext he⟩
  · exact (h he).elim

private theorem few_unique {l j : Ly} (he : degLy j = degLy l) (h : 3 ≤ degLy l)
    (hj : ¬Several j) (hl : ¬Several l) :
    j = l := by
  obtain ⟨k,rfl⟩ := not_several hl h
  obtain ⟨m,rfl⟩ := not_several hj (by rwa [he])
  simp at he; rw [he]

theorem nonflat (hn : 2 ≤ n) (ho : Odd n) :
    ∃ s, a.IA n s ∧ a.delta s (code [n]) ≠ 0 := by
  have hl := z_length (n:=n) (by omega)
  have ha := admissible_singleton.mpr hn
  have hne : A (code [n]) ≠ 0 := by simp [a.kz.mzv ha,ha.mzv_pos.ne']
  have e := exists_move_ia (w := code [n]) (by simp [code_count_true]) (by rwa [hl])
    (a.exists_move (by omega) hne)
  rw [hl] at e
  obtain ⟨s,hs,h⟩ := e
  rw [move,a.displacement hs.ord hl.le] at h
  exact ⟨s,hs,fun hz => h (by rw [hz,map_zero,mul_zero])⟩

private theorem rich_several {l : Ly} (hl : 3 ≤ degLy l) (hm : Several l) :
    a.Rich modified l := by
  obtain ⟨s,hs,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => if j = l then 1 else 0)
  apply a.rich_shift modified_length hs
  · rw [modified_several hm]
    change a.delta s (ordinary l) ≠ 0
    rw [he l rfl hm, ite_eq_left rfl]
    exact one_ne_zero
  · intro j hj hne
    by_cases h : Several j
    · rw [modified_several h]
      exact (he j hj h).trans (ite_eq_right hne)
    · rw [modified_single h,hj]
      exact hf

private theorem rich_one {l : Ly} (hl : 3 ≤ degLy l) (hm : ¬Several l) :
    a.Rich modified l := by
  have ho : Odd (degLy l) := by
    obtain ⟨k,e⟩ := not_several hm hl
    rw [e,degLy_oneThree]; exact ⟨k+1,by omega⟩
  obtain ⟨s,hs,hmoves⟩ := a.nonflat (by omega) ho
  obtain ⟨t,ht,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => -a.delta s (ordinary j))
  apply a.rich_shift modified_length (ht.mul hs)
  · rw [ht.mul_apply s (modified_length _).le,modified_single hm,hf,add_zero]
    exact hmoves
  · intro j hj hne
    have hjm : Several j := by
      by_contra h; exact hne (few_unique hj hl h hm)
    rw [ht.mul_apply s ((modified_length _).trans hj).le,
      modified_several hjm]
    change a.delta s (ordinary j) + a.delta t (ordinary j) = _
    rw [he j hj hjm,add_neg_cancel]

theorem modified_rich (l : Ly) : a.Rich modified l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two modified_two
  by_cases hm : Several l
  · exact a.rich_several h hm
  exact a.rich_one h hm

include a in
/-- Independence for modified Lyndon coordinates. -/
theorem modified_independent :
    AlgebraicIndependent ℚ (fun l => A (modified l)) :=
  a.independent id Function.injective_id a.modified_rich

/-! ## Deductions -/

include a

open IntermediateField in
theorem generators_Q : AlgebraicIndependent ℚ generators := by
  apply (a.modified_independent.comp _ generatorLy_bijective.1).replace_singletons
  intro i
  obtain ⟨c,hc,he⟩ := a.kz.generator_eq i
  apply mem_acl.mp
  apply le_acl
  change A (modified (generatorLy i)) ∈ _
  have eq : A (modified (generatorLy i)) = (c : ℂ)⁻¹ * generators i := by
    rw [he,zsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hc),one_mul]
  rw [eq]
  exact mul_mem (inv_mem (intCast_mem _ _)) (mem_adjoin_simple_self ℚ (generators i))

theorem generators_qbar : AlgebraicIndependent qbar generators :=
  a.generators_Q.algebraicClosure

theorem basis : HoffmanBasis :=
  ⟨(a.kz.hoffSpans ℚ).basis a.generators_Q, (a.kz.hoffSpans qbar).basis a.generators_qbar⟩

theorem free : FreeGenerators :=
  ⟨(a.kz.hoffSpans ℚ).free a.generators_Q, (a.kz.hoffSpans qbar).free a.generators_qbar⟩

end Actor

open IntermediateField

theorem HoffmanBasis.assemblyStep : ActorAssembly → HoffmanBasis := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.basis

theorem FreeGenerators.assemblyStep : ActorAssembly → FreeGenerators := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.free

theorem PiOddIndependent.assemblyStep : FreeGenerators → PiOddIndependent := by
  intro h
  have hi : Function.Injective (Option.map (Sum.inl : ℕ → ℕ ⊕ Multi)) := by
    rintro (_|_) (_|_) <;> simp
  unfold PiOddIndependent
  apply (h.2.1.comp _ hi).replace_singletons
  intro i
  apply mem_acl.mp
  apply le_acl
  cases i with
  | none => exact pow_mem (mem_adjoin_simple_self (↥qbar) (Real.pi : ℂ)) 2
  | some n => exact mem_adjoin_simple_self (↥qbar) _

theorem mzvSpace_transcendental (h : HoffmanBasis) {n : ℕ} (hn : n ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hmem : z ∈ mzvSpace qbar n) :
    Transcendental qbar z := by
  intro ha
  have hd : Disjoint (mzvSpace qbar n) (mzvSpace qbar 0) := by
    rw [(h.2.2.2 n).1, (h.2.2.2 0).1]
    exact h.2.1.disjoint_span_image (Set.disjoint_left.mpr (fun _ hw h0 =>
      hn ((Eq.symm hw).trans h0)))
  have hone : (1:ℂ) ∈ mzvSpace qbar 0 := by
    simpa using mzv_mem_space (E:=qbar) [] (admissible_digits [])
  have hc := isAlgebraic_iff_mem.mp ha
  have hz0 : z ∈ mzvSpace qbar 0 := by
    rw [← mul_one z]
    exact (mzvSpace qbar 0).smul_mem (⟨z,hc⟩ : qbar) hone
  exact hz (Submodule.disjoint_def.mp hd z hmem hz0)

theorem MZVTranscendence.assemblyStep : HoffmanBasis → MZVTranscendence := by
  intro h s hs hn
  exact mzvSpace_transcendental h (List.sum_pos s hs.1 hn).ne'
    (by exact_mod_cast hs.mzv_pos.ne') (mzv_mem_space s hs)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

module

public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

def encodeRat (q : ℚ) : RatCode := (q.num, q.den)

@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := Rat.num_div_den q

theorem surjective_decodeRat : Surjective decodeRat := fun q => ⟨_, decodeRat_encodeRat q⟩

@[effect] theorem eff_encodeRat : Eff encodeRat := by
  unfold encodeRat
  eff

@[effect] theorem eff_decodeRat : Eff decodeRat := by
  unfold decodeRat
  eff

@[effect] theorem eff_decodeCoeff : Eff decodeCoeff := by
  unfold decodeCoeff
  eff

section
open Polynomial


theorem surjective_decodeCoeff : Surjective decodeCoeff := by
  intro p
  induction p using (InvImage.wf degree wellFounded_lt).induction with
  | h p ih =>
    by_cases h : p = 0
    · exact ⟨[], h.symm⟩
    obtain ⟨l, hl⟩ := ih p.divX (degree_divX_lt h)
    refine ⟨encodeRat (p.coeff 0) :: l, ?_⟩
    change C (decodeRat _) + X * decodeCoeff l = p
    rw [decodeRat_encodeRat, hl, add_comm, X_mul_divX_add]

/-- Isolation and description of an algebraic number. -/
theorem exists_describes (x : algebraicClosure ℚ ℝ) :
    ∃ z : AlgCode, ∀ y : ℝ, z.describes y ↔ y = x := by
  obtain ⟨p, hp, hx⟩ := mem_algebraicClosure_iff.mp x.property
  let bad := p.rootSet ℝ \ {(x : ℝ)}
  have hf : bad.Finite := (rootSet_finite p ℝ).sdiff
  have hg : (x : ℝ) ∈ badᶜ := by simp [bad]
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hf.isClosed.isOpen_compl.mem_nhds hg)
  obtain ⟨s, has, hs⟩ := exists_rat_btwn ha
  obtain ⟨t, ht, htb⟩ := exists_rat_btwn hb
  obtain ⟨l, hl⟩ := surjective_decodeCoeff p
  refine ⟨(l, encodeRat s, encodeRat t), fun y => ?_⟩
  simp only [AlgCode.describes, decodeRat_encodeRat, hl]
  refine ⟨?_, by rintro rfl; exact ⟨hs, ht, hx⟩⟩

  rintro ⟨h₁,h₂,hy⟩
  by_contra hn
  exact hab ⟨has.trans h₁, h₂.trans htb⟩ ⟨mem_rootSet.mpr ⟨hp,hy⟩, hn⟩

theorem surjective_decodeAlg : Surjective decodeAlg := by
  intro x
  obtain ⟨z,h⟩ := exists_describes x
  refine ⟨z, ?_⟩
  have hu : ∃! y : algebraicClosure ℚ ℝ, z.describes y :=
    ⟨x, (h _).mpr rfl, fun y hy => Subtype.ext ((h y).mp hy)⟩
  rw [decodeAlg, dite_eq_left hu]
  exact Subtype.ext ((h _).mp hu.exists.choose_spec)


/-- Characterization of the real decoder including invalid codes. -/
theorem decodeAlg_graph (z : AlgCode) (x : ℝ) :
    x = (decodeAlg z : ℝ) ↔
      ((∃! y, z.describes y) → z.describes x) ∧
      (¬(∃! y, z.describes y) → x = 0) := by
  by_cases hp : decodeCoeff z.1 = 0
  · have lesser (y : ℝ) (hy : z.describes y) :
        ∃ r : algebraicClosure ℚ ℝ, (r : ℝ) ≠ y ∧ z.describes r := by
      obtain ⟨r,hr,hry⟩ := exists_rat_btwn hy.1
      exact ⟨⟨r, (algebraicClosure ℚ ℝ).algebraMap_mem r⟩, hry.ne, hr, hry.trans hy.2.1,
        by rw [hp, map_zero]⟩
    have hu : ¬(∃! y, z.describes y) := by
      rintro ⟨y,hy,h⟩
      obtain ⟨r,hr,hd⟩ := lesser _ hy
      exact hr (h _ hd)
    have hu' : ¬(∃! y : algebraicClosure ℚ ℝ, z.describes y) := by
      rintro ⟨y,hy,h⟩
      obtain ⟨r,hr,hd⟩ := lesser _ hy
      exact hr (congrArg _ (h r hd))
    rw [decodeAlg, dite_eq_right hu']
    simp only [hu, IsEmpty.forall_iff, true_and, not_false_eq_true, forall_const]
    rfl
  have alg (y : ℝ) (hy : z.describes y) : y ∈ algebraicClosure ℚ ℝ :=
    mem_algebraicClosure_iff.mpr ⟨_, hp, hy.2.2⟩

  have e : (∃! y, z.describes y) ↔ (∃! y : algebraicClosure ℚ ℝ, z.describes y) := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y, alg y hy⟩,hy,fun _ hz => Subtype.ext (h _ hz)⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy,fun w hw => congrArg Subtype.val (h ⟨w, alg w hw⟩ hw)⟩
  by_cases hu : ∃! y, z.describes y
  · rw [decodeAlg, dite_eq_left (e.mp hu)]
    have h := (e.mp hu).exists.choose_spec
    exact ⟨by rintro rfl; exact ⟨fun _ => h, fun hn => (hn hu).elim⟩,
      fun a => hu.unique (a.1 hu) h⟩
  · rw [decodeAlg, dite_eq_right (hu ∘ e.mpr)]
    simp [hu]

end

theorem ofReal_qbar (x : ℝ) :
    (x : ℂ) ∈ qbar ↔ x ∈ algebraicClosure ℚ ℝ := by
  rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
  let φ := Complex.ofRealAm.restrictScalars ℚ
  exact isAlgebraic_algHom_iff φ φ.injective

theorem star_qbar {z : ℂ} (h : z ∈ qbar) : starRingEnd ℂ z ∈ qbar :=
  let φ := Complex.conjAe.toAlgHom.restrictScalars ℚ
  mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff φ φ.injective).mpr
    (mem_algebraicClosure_iff.mp h))

theorem re_mem_alg {z : ℂ} (h : z ∈ qbar) : z.re ∈ algebraicClosure ℚ ℝ := by
  rw [← ofReal_qbar, Complex.re_eq_add_conj]
  exact qbar.div_mem (qbar.add_mem h (star_qbar h)) (ofNat_mem _ _)

theorem im_mem_alg {z : ℂ} (h : z ∈ qbar) : z.im ∈ algebraicClosure ℚ ℝ := by
  rw [← ofReal_qbar, Complex.im_eq_sub_conj]
  exact qbar.div_mem (qbar.sub_mem h (star_qbar h)) (qbar.mul_mem (ofNat_mem _ _) I_mem_qbar)

theorem surjective_decodeComplex : Surjective decodeComplex := by
  rintro ⟨z,h⟩
  obtain ⟨x,hx⟩ := surjective_decodeAlg ⟨_,re_mem_alg h⟩
  obtain ⟨y,hy⟩ := surjective_decodeAlg ⟨_,im_mem_alg h⟩
  refine ⟨(x,y), ?_⟩
  simp only [decodeComplex, hx, hy]
  rfl

@[effect] theorem eff_decodeAlg : Eff decodeAlg := by
  eff_intro z
  eff_use z
  · eff
  · rfl

@[effect] theorem eff_decodeComplex : Eff decodeComplex := by
  eff_intro z
  eff_use z
  · eff
  · rfl

@[effect] theorem can_enumerate_realAlg : Can (enumerate (algebraicClosure ℚ ℝ)) := by
  eff_enum decodeAlg
  · exact surjective_decodeAlg
  · eff
  · eff

@[effect] theorem can_enumerate_complexAlg : Can (enumerate qbar) := by
  eff_enum decodeComplex
  · exact surjective_decodeComplex
  · eff
  · eff

theorem can_exactR_iff (x : ℝ) :
    Can (exactR x) ↔ x ∈ algebraicClosure ℚ ℝ := by
  constructor
  · rintro ⟨_, z, h, _⟩
    rw [← h]
    exact (decodeAlg z).property
  · intro h
    exact can_enumerate_realAlg.of_enumerate ⟨x,h⟩

theorem can_exactC_iff (x : ℂ) :
    Can (exactC x) ↔ x ∈ qbar := by
  constructor
  · rintro ⟨_, z, h, _⟩
    rw [← h]
    exact (decodeComplex z).property
  · intro h
    exact can_enumerate_complexAlg.of_enumerate ⟨x,h⟩


@[effect] theorem can_exact_re :
    Can (ALL z, exactC z ⟶ₑ exactR z.re) := by
  eff_intro z h
  eff_obtain l hl := h
  eff_use l.1
  · eff
  · rw [← hl]
    rfl

@[effect] theorem can_exact_im :
    Can (ALL z, exactC z ⟶ₑ exactR z.im) := by
  eff_intro z h
  eff_obtain l hl := h
  eff_use l.2
  · eff
  · rw [← hl]
    rfl

@[effect] theorem can_exact_mk :
    Can (ALL x y, exactR x ⟶ₑ exactR y ⟶ₑ exactC ⟨x,y⟩) := by
  eff_intro x y hx hy
  eff_obtain u hu := hx
  eff_obtain v hv := hy
  eff_use (u,v)
  · eff
  · rw [← hu, ← hv]
    rfl

@[effect] theorem eff_mkAlgComplex : Eff mkAlgComplex := by
  eff_intro (x,hx) (y,hy)
  eff_change exactC ⟨x,y⟩
  eff_apply can_exact_mk
  · eff_apply hx
  · eff_apply hy

/-! ## Multivariate polynomials -/

open MvPolynomial

@[effect] theorem can_decodePoly :
    Can (ALL (α : Type) (R : Type*) [CommSemiring R] [ERep α] [ERep R],
      semiringOps R ⟶ₑ getE (@decodePoly α R _)) := by
  unfold decodePoly
  eff

section
variable {α : Type} {R : Type*} [CommSemiring R]
variable (dec : α → R) (n : ℕ)

@[simp] theorem decodePoly_nil : decodePoly dec n [] = 0 := by simp [decodePoly]


@[simp] theorem decodePoly_const (z : α) :
    decodePoly dec n [([], z)] = C (dec z) := by
  simp [decodePoly]

@[simp] theorem decodePoly_append (l r : PolyCode α) :
    decodePoly dec n (l ++ r) = decodePoly dec n l + decodePoly dec n r := by
  simp [decodePoly]

theorem decodePoly_mul_X (l : PolyCode α) (i : Fin n) :
    decodePoly dec n (l.map fun t => (i.val :: t.1, t.2)) = decodePoly dec n l * X i := by
  unfold decodePoly
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, dite_eq_left i.isLt, Fin.eta]
    rw [ih, add_mul, mul_assoc, mul_comm (X i)]

theorem surjective_decodePoly (h : Surjective dec) :
    Surjective (decodePoly dec n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨z,rfl⟩ := h a
    exact ⟨_, decodePoly_const dec n z⟩
  | add _ _ ih jj =>
    obtain ⟨l,rfl⟩ := ih
    obtain ⟨r,rfl⟩ := jj
    exact ⟨_, decodePoly_append dec n l r⟩
  | mul_X _ i ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨_, decodePoly_mul_X dec n l i⟩

end


/-- Encode a polynomial, ensuring well-formedness of coefficients
and variable indices. -/
theorem can_encodePoly_good :
    Can (ALL (α : Type) (R : Type*) [CommSemiring R] [ERep α] [ERep R]
      (dec : α → R) (good : α → Prop) (n : ℕ),
      (INPUT r : R, FIND z, dec z = r ∧ good z) ⟶ₑ
      INPUT p : MvPolynomial (Fin n) R, FIND l : PolyCode α,
        decodePoly dec n l = p ∧ ∀ t ∈ l, good t.2 ∧ ∀ i ∈ t.1, i < n) := by
  eff_intro' α R dec good n +step
  eff_apply Mv.can_induction R (Fin n) _
  · eff_use []
    · eff
    · simp
  · eff_intro r
    eff_obtain z h := step r
    · eff
    eff_use [([],z)]
    · eff
    · simp [h]
  · eff_intro p q ih jj
    eff_obtain l hl := ih
    eff_obtain r hr := jj
    eff_use l ++ r
    · eff
    · refine ⟨by simp [hl, hr], ?_⟩
      exact fun t h => (List.mem_append.mp h).elim (hl.2 t) (hr.2 t)
  · eff_intro p i ih
    eff_obtain l hl := ih
    eff_use l.map fun t => (i.val :: t.1, t.2)
    · eff
    · refine ⟨by rw [decodePoly_mul_X, hl.1], ?_⟩
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      refine ⟨(hl.2 u hu).1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|h
      · exact i.isLt
      exact (hl.2 u hu).2 j h


theorem can_encodePoly :
    Can (ALL (α : Type) (R : Type*) [CommSemiring R] [ERep α] [ERep R]
      (dec : α → R) (n : ℕ),
      (INPUT r : R, FIND z, dec z = r) ⟶ₑ
      INPUT p : MvPolynomial (Fin n) R, FIND l : PolyCode α,
        decodePoly dec n l = p) := by
  eff_intro' α R dec n +step p
  eff_obtain l hl := can_encodePoly_good α R dec (fun _ => True) n p
  · simp only [and_true]
    eff_apply step
  · eff
  eff_use l
  · eff
  · exact hl.1

end OAI.NumberTheory.Transcendence.Effective

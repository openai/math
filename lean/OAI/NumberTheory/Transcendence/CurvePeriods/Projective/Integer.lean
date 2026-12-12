module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.QMarks
public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight

/-!
# Integer and projective formulations over ℚ

As in paper 6 §fields. We first work with the absolute values of local form
evaluations; normalization only involves these real numbers. Then we bridge
the chosen conventions for marking places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Real qMarks
open scoped Classical

variable {d : Type} [Fintype d]

def IntegerConclusion (m : (d → ℤ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
    ∀ x : d → ℤ, x ≠ 0 → m x ≤ ‖x‖ ^ (-ε) →
      ∃ W ∈ U, (fun i => (x i : ℚ)) ∈ W

variable {S : Marks ℚ} {m : S → (d → ℚ) → d → ℝ}

lemma normalizedProduct_eq (x : d → ℚ) :
    normalizedProduct m x =
    (∏ v, ∏ i, m v x i) / (∏ v : S, supNormAt v.val x) ^ Fintype.card d := by
  simp [normalizedProduct, Finset.prod_div_distrib, Finset.prod_pow]

def raw (m : S → (d → ℚ) → d → ℝ) (x : d → ℤ) : ℝ :=
  ∏ v, ∏ i, m v (fun j => (x j : ℚ)) i

lemma IntegerConclusion.of_projective (hd : 2 ≤ Fintype.card d) (h : ProductConclusion S m) :
    IntegerConclusion (raw m) := by
  intro ε hε
  obtain ⟨U,hU,cov⟩ := h (ε/2) (by positivity)
  have hf := (isCompact_closedBall (0 : d → ℤ) 1).finite_of_discrete
  let line (x : d → ℤ) := Submodule.span ℚ {fun i => (x i : ℚ)}
  refine ⟨U ∪ hf.toFinset.image line, ?_, ?_⟩
  · intro W hW
    obtain hW|hW := Finset.mem_union.mp hW
    · exact hU W hW
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hW
    intro he
    have hh := finrank_span_le_card (R := ℚ) {fun i => (x i : ℚ)}
    rw [show Submodule.span ℚ _ = ⊤ from he] at hh
    simp at hh
    omega
  intro x hx hi
  rcases le_or_gt ‖x‖ 1 with hsmall|hlarge
  · refine ⟨line x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_),
      Submodule.subset_span rfl⟩
    simpa using hsmall
  have ha := exp_projHt_le_prod S hx
  have hb := ha.trans (prod_supNormAt_le_norm S x)
  refine (cov _ (castVec_ne_zero hx) ?_).imp
    (fun W hh => ⟨Finset.mem_union_left _ hh.1, hh.2⟩)
  rw [normalizedProduct_eq, div_lt_iff₀ (pow_pos ((exp_pos _).trans_le ha) _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le ha _) (exp_pos _).le)
  have hh : ‖x‖ ^ (-ε) < ‖x‖ ^ (-(ε/2)) :=
    rpow_lt_rpow_of_exponent_lt hlarge (by linarith)
  refine ((hi.trans_lt hh).trans_le
    (rpow_le_rpow_of_nonpos (exp_pos _) hb (by linarith))).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_mul]
  congr 1
  ring

lemma ProductConclusion.of_integer
    (hscale : ∀ v (a : ℚ) x i, m v (a • x) i = v.val.abv a * m v x i)
    (h : IntegerConclusion (raw m)) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨U,hU,cov⟩ := h ε hε
  refine ⟨U,hU,?_⟩
  intro x hx hi
  obtain ⟨a,y,rfl,hg⟩ := exists_primitive_repr hx
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simp [← Pi.zero_def])
  refine (cov y hy ?_).imp (fun W hh => ⟨hh.1, W.smul_mem _ hh.2⟩)
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he (z : d → ℚ) : normalizedProduct m (a • z) = normalizedProduct m z := by
    unfold normalizedProduct
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun _ _ => by
      rw [hscale, supNormAt_smul, mul_div_mul_left _ _ (v.val.abv.pos ha).ne']
  rw [he, normalizedProduct_eq, S.prod (fun v => supNormAt v.val _),
    projHt_smul ha, projHt_gcd hg] at hi
  simp only [Fintype.prod_unique, supNormAt_finite_gcd _ hg, Finset.prod_const_one,
    supNormAt_inf_intCast, mul_one] at hi
  rw [div_lt_iff₀ (pow_pos hnorm _)] at hi
  apply hi.le.trans
  rw [rpow_def_of_pos hnorm, ← exp_log hnorm, ← exp_nat_mul, ← exp_add]
  exact le_of_eq (by simp; ring_nf)

section Rows
variable {F G : Type} [NormedField F] [NormedField G]

def QR (E : Set F) (val : (d → ℚ) → d → ℝ) : Prop :=
  ∃ M : Matrix d d F, LinearIndependent F M.row ∧ (∀ i j, M i j ∈ E) ∧
    val = (fun x i => ‖M.mulVec (fun j => (x j : F)) i‖)

variable {E : Set F} {D : Set G} {val : (d → ℚ) → d → ℝ}

lemma QR.map (f : F →+* G) (hf : ∀ x, ‖f x‖ = ‖x‖) (hD : Set.MapsTo f E D)
    (h : QR E val) : QR D val := by
  obtain ⟨M,hli,hm,rfl⟩ := h
  refine ⟨M.map f, ?_, fun i j => hD (hm i j), ?_⟩
  · rw [Matrix.linearIndependent_rows_iff_isUnit] at hli ⊢
    exact hli.map f.mapMatrix
  · funext x i
    rw [← hf, f.map_mulVec]
    simp [Function.comp_def]

lemma QR.iff_equiv (e : F ≃+* G) (hf : ∀ x, ‖e x‖ = ‖x‖) (hD : ∀ x, x ∈ E ↔ e x ∈ D) :
    QR E val ↔ QR D val :=
  ⟨QR.map e.toRingHom hf (fun x => (hD x).mp),
   QR.map e.symm.toRingHom (by
      intro y
      change ‖e.symm y‖ = _
      rw [← hf, RingEquiv.apply_symm_apply])
     (fun y hy => (hD (e.symm y)).mpr (by simpa))⟩

lemma QR.scale [CharZero F] (h : QR E val) (a : ℚ) (x : d → ℚ) (i : d) :
    val (a • x) i = ‖(a : F)‖ * val x i := by
  obtain ⟨M,_,_,rfl⟩ := h
  dsimp only
  rw [show (fun j => ((a • x) j : F)) = (a : F) • (fun j => (x j : F)) by ext; simp,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]

end Rows

attribute [local instance 2000] Place.instAlgebraCompletion

lemma joint_iff (C : LocalCoeff S) :
    JointSubspace S C ↔ ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
      ∀ m : S → (d → ℚ) → d → ℝ,
        (∀ v, QR (C v : Set v.val.Completion) (m v)) → IntegerConclusion (raw m) := by
  constructor
  · intro h d _ hd m hm
    choose M hli hM he using hm
    apply IntegerConclusion.of_projective hd
    rw [funext he]
    exact h d hd M hli hM
  · intro h d _ hd M hli hM
    let m v (x : d → ℚ) i := ‖(M v).mulVec (fun j => (x j : v.val.Completion)) i‖
    have hm v : QR (C v : Set v.val.Completion) (m v) := ⟨M v,hli v,hM v,rfl⟩
    change ProductConclusion S m
    refine ProductConclusion.of_integer ?_ (h d hd m hm)
    intro v a x i
    rw [(hm v).scale]
    exact congrArg (· * _) (v.val.norm_algebraMap a)

variable {s : Finset Nat.Primes}
attribute [local instance] Arith.primes_fact

section
variable {F : Type} [NormedField F] [CharZero F] {P : s → Type}
  [∀ p, NormedField (P p)] [∀ p, CharZero (P p)]

omit [CharZero F] [∀ p, CharZero (P p)] in
lemma raw_eq (a : Matrix d d F) (b : ∀ p, Matrix d d (P p))
    (m : qMarks s → (d → ℚ) → d → ℝ)
    (ha : m (arch s) = fun x i => ‖a.mulVec (fun j => (x j : F)) i‖)
    (hb : ∀ p, m (fin p) = fun x i => ‖(b p).mulVec (fun j => (x j : P p)) i‖) :
    raw m = fun x =>
      (∏ i, ‖a.mulVec (fun j => x j) i‖) *
      (∏ p, ∏ i, ‖(b p).mulVec (fun j => x j) i‖) := by
  funext x
  rw [raw, qMarks.prod]
  simp [ha, hb]

lemma integer_iff (E : IntermediateField ℚ F) (D : ∀ p, IntermediateField ℚ (P p)) :
    IntegerProduct s E D ↔ ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
      ∀ m : qMarks s → (d → ℚ) → d → ℝ,
        QR (E : Set F) (m (arch s)) → (∀ p, QR (D p : Set (P p)) (m (fin p))) →
        IntegerConclusion (raw m) := by
  constructor
  · rintro h d _ hd m ⟨a,hli,ha,ea⟩ hp
    choose b hli' hb eb using hp
    rw [raw_eq a b m ea eb]
    exact h d hd a b hli hli' ha hb
  · intro h d _ hd a b hli hli' ha hb
    let m : qMarks s → (d → ℚ) → d → ℝ :=
      qMarks.elim (fun x i => ‖a.mulVec (fun j => (x j : F)) i‖)
        (fun p x i => ‖(b p).mulVec (fun j => (x j : P p)) i‖)
    have hm := h d hd m ⟨a,hli,ha, by simp [m]⟩
      (fun p => ⟨b p,hli' p,hb p, by simp [m]⟩)
    rw [raw_eq a b m (by simp [m]) (fun _ => by simp [m])] at hm
    exact hm

end

lemma coeff_qr (E : IntermediateField ℚ ℝ) (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val])
    (m : qMarks s → (d → ℚ) → d → ℝ) :
    (∀ v, QR (coeff E D v : Set v.val.Completion) (m v)) ↔
      QR (E : Set ℝ) (m (arch s)) ∧ (∀ p, QR (D p : Set ℚ_[p.val.val]) (m (fin p))) := by
  have a : QR (coeff E D (arch s) : Set _) (m (arch s)) ↔ QR (E : Set ℝ) (m (arch s)) :=
    QR.iff_equiv (archEquiv s).toRingEquiv (fun _ => norm_archEquiv _)
      (by rw [coeff_arch]; exact fun _ => Iff.rfl)
  have b p : QR (coeff E D (fin p) : Set _) (m (fin p)) ↔ QR (D p : Set _) (m (fin p)) :=
    QR.iff_equiv (finEquiv p).toRingEquiv (fun _ => norm_finEquiv _ _)
      (by rw [coeff_fin]; exact fun _ => Iff.rfl)
  exact ⟨fun h => ⟨a.mp (h _), fun p => (b p).mp (h _)⟩,
    fun h => qMarks.elim (a.mpr h.1) (fun p => (b p).mpr (h.2 p))⟩

public theorem IntegerEquivalence.assemblyStep : IntegerEquivalence := by
  intro s E D
  rw [integer_iff, joint_iff]
  simp only [coeff_qr, and_imp]

lemma integer_of_projective (E : IntermediateField ℚ ℂ)
    (h : ProjectiveAt (qMarks s) E) :
    IntegerProduct s E (P := fun p => PadicAlgCl p.val.val)
      (fun _ => algebraicClosure ℚ _) := by
  rw [integer_iff]
  intro d _ hd m ha hb
  apply IntegerConclusion.of_projective hd
  have hm : ∀ v : qMarks s,
      QR (coeffFieldAt E v.val.base : Set (closureAt v.val.base)) (m v) := by
    refine qMarks.elim ha ?_
    intro p
    rw [fin_val, Place.base_fin, qFinPlace_resPrime]
    exact hb p
  choose M hli hM he using hm
  rw [funext he]
  exact h d hd (fun _ => Rat.castHom _) (by
    intro v x
    have hpos : 0 < Nat.card {σ : ℚ →+* closureAt v.val.base //
        Emb.place ⟨_,σ⟩ = v.val} := by rw [Emb.card_place_fiber]; exact v.val.deg_pos
    obtain ⟨⟨σ,hσ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    rw [Subsingleton.elim (Rat.castHom _) σ]
    let w : Emb ℚ := ⟨_,σ⟩
    exact (w.norm_hom x).trans (by rw [← w.place_abv, show w.place = _ from hσ])) M hli hM

public theorem IntegerProduct.transfer
    {A B : Type} [NormedField A] [CharZero A] [NormedField B] [CharZero B]
    {E : IntermediateField ℚ A} {F : IntermediateField ℚ B}
    {P Q : s → Type}
    [∀ p, NormedField (P p)] [∀ p, CharZero (P p)] [∀ p, NormedField (Q p)] [∀ p, CharZero (Q p)]
    {D : ∀ p, IntermediateField ℚ (P p)} {C : ∀ p, IntermediateField ℚ (Q p)}
    (h : IntegerProduct s F C)
    (a : A →+* B) (ha : ∀ x, ‖a x‖ = ‖x‖) (hE : ∀ x ∈ E, a x ∈ F)
    (b : ∀ p, P p →+* Q p) (hb : ∀ p x, ‖b p x‖ = ‖x‖) (hD : ∀ p x, x ∈ D p → b p x ∈ C p) :
    IntegerProduct s E D := by
  rw [integer_iff] at h ⊢
  exact fun d _ hd m h₁ h₂ => h d hd m
    (h₁.map a ha (fun _ => hE _)) (fun p => (h₂ p).map (b p) (hb p) (fun _ => hD p _))

public theorem IntegerTheorem.assemblyStep (h : ProjectiveTheorem) : IntegerTheorem :=
  fun _ => integer_of_projective _ (h ℚ _)

public theorem RPInteger.assemblyStep (h : IntegerTheorem) : RPInteger :=
  fun s => IntegerProduct.transfer (h s)
    (algebraMap ℝ ℂ) (norm_algebraMap' _) (fun _ hx => hx)
    (fun _ => algebraMap _ _) (fun _ => norm_algebraMap' _)
    (fun p _ hx => mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp hx).algHom
      (algebraMap ℚ_[p.val.val] (PadicAlgCl p.val.val)).toRatAlgHom))

public theorem IQReal.assemblyStep (h : RPInteger) : IQReal :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))

public theorem IQComplex.assemblyStep (h : IntegerTheorem) : IQComplex :=
  IntegerProduct.transfer (h ∅) (RingHom.id _) (fun _ => rfl) (fun _ hx => hx)
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))
    (fun p => False.elim ((Finset.notMem_empty _) p.property))

end OAI.NumberTheory.Transcendence.CurvePeriods

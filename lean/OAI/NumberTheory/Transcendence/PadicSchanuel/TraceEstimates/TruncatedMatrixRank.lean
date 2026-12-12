module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.ResponseSpan
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagOperators

/-!
# Ranks of truncated model matrices

A filtered shear preserves the ranks of the truncated test matrices when lifts
are changed without changing their prescribed jets. For exact lifts, the input
rows are controlled by the number of eligible polynomial coordinates. The
output rows are controlled by the dimension of the response span.
-/

@[expose] public noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

open MvPolynomial Matrix PolyAction Polylogarithm

variable {r : FilteredTestSystem} {F : Type*} [Field F] {i : ℕ}

local notation "𝔻" => (Fin r.n ⊕ Fin r.n)
local notation "𝓐" => Jet (ThetaLimit r.n) i F
local notation "𝓧" => Jet 𝔻 i F

/-- Desired slot values achieved exactly in the jet algebra at given depth.
Absorb the global power into the multiplier `B`. -/
def ExactLiftAgreement (s : r.JetRankData F i) (τ : F) (B : 𝓐) (h : r.shape.Lifts F) : Prop :=
  ∀ o k, Jet.mk i (h o k) =
    τ ^ r.shape.grade (.inr k) • (B * s.plan o k)

theorem ExactLiftAgreement.trunc {s : r.JetRankData F i} {τ : F} {B : 𝓐} {h}
    (hs : s.ExactLiftAgreement τ B h) {j} (hj : j ≤ i) :
    (s.trunc hj).ExactLiftAgreement τ (Jet.trunc hj B) h := by
  intro o k
  simpa only [Jet.trunc_mk, map_smul, map_mul, trunc_plan] using congrArg (Jet.trunc hj) (hs o k)

/-! ### Changing the lifts -/

/-- Agreement at the scheduled levels. -/
def Match (h h' : r.shape.Lifts F) : Prop :=
  ∀ (o : Bool) (k : r.shape.In) (d : ThetaLimit r.n →₀ ℕ),
    d.degree < r.shape.level k → (h o k).coeff d = (h' o k).coeff d

theorem Match.symm {h h' : r.shape.Lifts F} (he : Match h h') :
    Match h' h := fun o k d hd => (he o k d hd).symm

theorem LiftAgreement.strong {s : r.JetRankData F (r.R-1)} {τ A h}
    (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0) :
    ∃ h', Match h h' ∧ s.ExactLiftAgreement τ (τ⁻¹ ^ r.R • A) h' := by
  refine ⟨fun o k => Jet.repr ((τ⁻¹ ^ r.shape.level k) • (A * s.plan o k)),
    fun o k d hd => ?_, fun o k => ?_⟩
  · rw [Jet.coeff_repr]
    exact ha o k d hd
  · rw [Jet.mk_repr, smul_mul_assoc, smul_smul]
    congr 1
    let n := r.shape.grade (.inr k)
    have e : n + r.shape.level k = r.R := r.shape.grade_add_idx (.inr k)
    conv_rhs => rhs; rw [← e,pow_add]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ,one_pow,one_mul]

/-- Compensating row operation. Compare `Low.cross_raises`, `PureGap.gap`
in the Polylogarithm library using the same degree calculation. -/
theorem Match.shear {h h' : r.shape.Lifts F} (he : Match h h') (ℓ) :
    ∃ L : Matrix r.Wire r.Wire F,
      (r.shape.model ℓ h)⁻¹.val = L * (r.shape.model ℓ h')⁻¹.val ∧
      ∀ i j, L i j ≠ 0 → r.shape.idx j ≤ r.shape.idx i := by
  refine ⟨(r.shape.shear (h-h')).val, ?_, ?_⟩
  · rw [Shape.inv_model,Shape.inv_model,← Units.val_mul,← mul_assoc,
      ← Shape.shear_add,sub_add_cancel]
  · intro i j
    rw [Shape.val_shear,Shape.shearMat]
    rcases i with i|i <;> rcases j with j|j
    · by_cases h : i = j <;> simp [h]
    · intro ne
      rw [fromBlocks_apply₁₂,Shape.cross_apply,← mem_support_iff] at ne
      obtain ⟨k,d,hd,eq⟩ := r.shape.spoke_degree ne
      rw [Shape.idx_inl,Shape.idx_inr]
      by_contra! lt
      rw [mem_support_iff, Pi.sub_apply, Pi.sub_apply, coeff_sub] at hd
      exact hd (sub_eq_zero.mpr (he i.1 k d (by omega)))
    · simp
    · by_cases h : i = j <;> simp [h]

/-! ### Output columns -/

private theorem taylor {σ : Type*} [Finite σ] {A : Type*} [CommRing A] [Algebra F A]
    (a b : σ → A) (p : MvPolynomial σ F) {d} (hp : p.totalDegree ≤ d) :
    aeval (a+b) p = ∑ j : Mon σ d, aeval a (hasse j.val p) * monoEval j.val b := by
  have h : (hasseSeries p).totalDegree ≤ d := by simpa using hp
  change eval₂Hom (algebraMap F A) _ _ = _
  rw [← eval₂Hom_hasseSeries, ← map_coeffVec_dotProduct _ _ h]
  rfl

private theorem collapse (h : r.shape.Lifts F) (o) (A : 𝓐) (b : Fin r.h → 𝓐)
    (hb : ∀ d, Jet.mk i (h o (.inr d)) = A * monoEval d.val b)
    (p : MvPolynomial (Fin r.h) F) (hp : p.totalDegree ≤ r.d) :
    Jet.mk i (r.shape.polyOp h o p) =
      A * aeval ((Jet.X i ∘ r.shape.sel) + b) p := by
  have e : (Jet.mk i).comp (rename r.shape.sel) =
      aeval (R := F) (Jet.X i ∘ r.shape.sel) := by ext; simp
  rw [Shape.polyOp_apply, map_sum, taylor _ _ p hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul,hb,← AlgHom.comp_apply,e,mul_assoc,mul_comm (monoEval _ _)]

private theorem pin_inPoly (ℓ : ThetaLimit r.n → F) (d : r.shape.Pin) :
    r.shape.inPoly ((r.shape.inMat (-ℓ)).col (.inr d)) =
      monoEval d.val (affine 1 (ℓ ∘ r.shape.sel)) := by
  change fromCoeffs (affMat _ 1 (-((-ℓ) ∘ r.shape.sel)) d) = _
  rw [fromCoeffs_affMat, show -((-ℓ) ∘ r.shape.sel) = ℓ ∘ r.shape.sel by ext; simp]

private theorem tag_applyOp (h : r.shape.Lifts F) (ℓ : ThetaLimit r.n → F) (o)
    (k : r.Tag) :
    r.shape.applyOp h o ((r.shape.inMat (-ℓ)).col (.inl k)) = h o (.inl k) := by
  rw [Shape.applyOp_eq, Fintype.sum_sum_type]
  simpa [Shape.inMat, Matrix.one_apply, ite_smul] using r.shape.spoke_inl h o k

private theorem pin_applyOp (h : r.shape.Lifts F) (ℓ : ThetaLimit r.n → F) (o)
    (d : r.shape.Pin) :
    let x := (r.shape.inMat (-ℓ)).col (.inr d)
    r.shape.applyOp h o x = r.shape.polyOp h o (r.shape.inPoly x) := by
  simp [Shape.applyOp, Shape.inMat]

private theorem stretch {σ : Type*} {d} {A : Type*} [CommRing A] [Algebra F A]
    (m : Mon σ d) (x : σ → A) (b : F) :
    monoEval m.val (b • x) = (b ^ m.val.degree) • monoEval m.val x := by
  rw [← evalVec_eq, ← evalVec_eq, Algebra.smul_def (b ^ _), map_pow, ← evalVec_smul]
  rw [show b • x = (algebraMap F A b) • x from funext fun c => Algebra.smul_def ..]

/-- Increment in x-space for Taylor. -/
def jump (s : r.JetRankData F i) (τ : F) : Fin r.h → 𝓧 :=
  τ⁻¹ • (fun j => -(s.X (.inr (r.sel j)) - 1))

private theorem apply_jump (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F) (j) :
    aeval ((Jet.X i ∘ r.shape.sel) + (Jet.rename ThetaLimit.x ∘ s.jump τ))
      (affine 1 (ℓ ∘ r.shape.sel) j) = Jet.rename ThetaLimit.x (s.pins τ ℓ j) := by
  simp [affine,Matrix.one_apply,pins,jump,smul_sub]
  abel

namespace ExactLiftAgreement

variable {s : r.JetRankData F i} {τ : F} {B : Jet (ThetaLimit r.n) i F} {h : r.shape.Lifts F}
  (hs : s.ExactLiftAgreement τ B h) (hτ : τ ≠ 0) (ℓ : ThetaLimit r.n → F)

include hs hτ

private theorem pin (o : Bool) (d : r.shape.Pin) :
    Jet.mk i (h o (.inr d)) =
      cond o 0 (τ ^ r.d • B) * monoEval d.val (Jet.rename ThetaLimit.x ∘ s.jump τ) := by
  rw [hs,grade_pin]
  cases o
  · rw [plan,Bool.cond_false,Function.comp_def, ← map_monoEval,jump,stretch d,map_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    have hd : d.val.degree ≤ r.d := d.le
    rw [inv_pow,← pow_sub₀ _ hτ hd]
  · simp [plan]

theorem eval (o : Bool) (k : r.shape.In) :
    Jet.mk i (r.shape.applyOp h o ((r.shape.inMat (-ℓ)).col k)) =
      B * s.response τ ℓ (.inr k) o := by
  rcases k with k | d
  · rw [tag_applyOp, hs, grade_tag, pow_zero, one_smul, response_plan]
  · rw [pin_applyOp, collapse _ _ _ _ (hs.pin hτ o) _ (r.shape.inPoly_le _),
      pin_inPoly,map_monoEval,response_pin]
    rw [funext (apply_jump s τ ℓ)]
    rw [← map_monoEval]
    cases o <;> simp

theorem entry (j : r.shape.Out) (hj : j.2.val.degree ≤ i) (k : r.shape.In) :
    (r.shape.model ℓ h)⁻¹.val (.inl j) (.inr k) =
      Jet.coeff j.2.val (B * s.response τ ℓ (.inr k) j.1) := by
  rw [Shape.val_inv_model, fromBlocks_apply₁₂,
    ← hs.eval hτ, Jet.coeff_mk hj, ← Shape.cross_mulVec]
  rfl

end ExactLiftAgreement

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

/-!
## Ranks of the tested rows
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

open Matrix Module Polylogarithm

variable {F : Type*} [Field F]

/-! ### High rows -/

variable (r : FilteredTestSystem)

/-- Grade > R−1−i. -/
abbrev high (i : ℕ) (w : r.Wire) :=
  r.R - 1 - i < r.shape.grade w

abbrev High (i : ℕ) := {w // high r i w}
abbrev HighOut (i : ℕ) := {j : r.shape.Out // high r i (.inl j)}
abbrev HighPin (i : ℕ) := {j // high r i (r.pin j)}

theorem high_iff {i} (hi : i < r.R) (w) :
    high r i w ↔ r.shape.idx w ≤ i := by
  change r.R - 1 - i < r.R - _ ↔ _
  omega

/-- Cost for high polynomial-input rows. -/
def tariff (p : Test) (i : ℕ) : ℕ :=
  if p.picks .Ph then Fintype.card (HighPin r i)
  else if p.picks .Pc then (if r.R - 1 - i < r.d then 1 else 0)
  else 0

variable {r} (ℓ : ThetaLimit r.n → F) (h : r.shape.Lifts F) (p : Test) (i : ℕ)

/-- Tested matrix in model coordinates. -/
def image : Matrix r.Wire (r.Keys p) F :=
  (r.shape.model ℓ h)⁻¹.val * r.mat p F

def full : Matrix (High r i) (r.Keys p) F :=
  (image ℓ h p).submatrix Subtype.val id

def output : Matrix (HighOut r i) (r.Keys p) F :=
  (image ℓ h p).submatrix (fun j => .inl j.val) id

def input : Matrix (HighPin r i) (r.Keys p) F :=
  (image ℓ h p).submatrix (fun j => r.pin j.val) id

def charge : ℕ := (full ℓ h p i).rank

theorem output_le :
    (output ℓ h p i).rank ≤ charge ℓ h p i :=
  rank_submatrix_le (full ℓ h p i)
    (fun j : HighOut r i => ⟨.inl j.val, j.property⟩) id

/-! ### Input cost -/

theorem pin_entry (d k) :
    image ℓ h p (r.pin d) k =
      ∑ j, center _ ((-ℓ) ∘ r.shape.sel) d j * r.mat p F (r.pin j) k := by
  rw [image, Shape.val_inv_model]
  simp [mul_apply, Fintype.sum_sum_type, Shape.inMat, pin]

theorem input_le :
    (input ℓ h p i).rank ≤ tariff r p i := by
  unfold tariff
  split
  · exact rank_le_card_height _
  rename_i hph
  have fac : input ℓ h p i =
      vecMulVec (fun j => center _ ((-ℓ) ∘ r.shape.sel) j.val 0) (r.mat p F (r.pin 0)) := by
    ext d k
    change image ℓ h p (r.pin d.val) k = _
    rw [pin_entry, Fintype.sum_eq_single 0]
    · rfl
    · intro j hj
      rw [r.row_zero p, mul_zero]
      · simpa only [allowed, shade_pin, ite_eq_right hj] using hph
      · simp [shade_pin, hj, Test.links, Shade.extra]
  rw [fac]
  split
  · split
    · exact rank_vecMulVec_le ..
    · rename_i hd
      have : IsEmpty (HighPin r i) := ⟨by
        rintro ⟨j,hj⟩
        rw [high, grade_pin] at hj
        omega⟩
      exact (rank_le_card_height _).trans_eq Fintype.card_eq_zero
  · rename_i hc
    have : r.mat p F (r.pin 0) = 0 := by
      funext k
      apply r.row_zero
      · simpa [allowed, shade_pin] using hc
      · simp [shade_pin, Test.links, Shade.extra]
    have z (v : HighPin r i → F) : vecMulVec v (r.mat p F (r.pin 0)) = 0 := by
      ext
      simp [this, vecMulVec]
    rw [z, rank_zero]

theorem charge_le :
    charge ℓ h p i ≤ tariff r p i + (output ℓ h p i).rank := by
  refine le_trans ?_ (Nat.add_le_add_right (input_le ℓ h p i) _)
  simp only [charge, rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j | (t | d), hj⟩,rfl⟩
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  · rw [high, grade_tag] at hj
    omega
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨d,hj⟩,rfl⟩)

theorem charge_XTVout :
    charge ℓ h .XTVout i ≤ Fintype.card (HighOut r i) := by
  apply (charge_le ..).trans
  rw [show tariff r .XTVout i = 0 from rfl, Nat.zero_add]
  exact rank_le_card_height _

/-! ### Changing lifts -/

variable {h}

private theorem Match.le_charge {h'} (he : Match h h') :
    charge ℓ h p i ≤ charge ℓ h' p i := by
  obtain ⟨L,e,tri⟩ := he.shear ℓ
  have e' : image ℓ h p = L * image ℓ h' p := by rw [image, image, e, Matrix.mul_assoc]
  have fac : full ℓ h p i = (L.submatrix Subtype.val Subtype.val) * full ℓ h' p i := by
    ext j k
    simp only [full, e', submatrix_apply, id_eq, mul_apply]
    refine (Fintype.sum_subtype_add_sum_subtype (high r i) _).symm.trans ?_
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {w // ¬high r i w})),add_zero]
    intro w _
    exact mul_eq_zero_of_left (by
      by_contra ne
      exact w.property (lt_of_lt_of_le j.property (Nat.sub_le_sub_left (tri _ _ ne) _))) _
  rw [charge, fac]
  exact rank_mul_le_right ..

theorem Match.eq_charge {h'} (he : Match h h') :
    charge ℓ h p i = charge ℓ h' p i :=
  le_antisymm (he.le_charge ..) (he.symm.le_charge ..)

/-! ### Zero lifts -/

private theorem out_zero (hp : p.picks .Out = false) (j k) :
    r.mat p F (.inl j) k = 0 :=
  r.row_zero p
    (by simpa [allowed, shade] using hp)
    (by simp [shade, Test.links, Shade.extra]) k

theorem charge_zero (hp : p.picks .Out = false) :
    charge ℓ 0 p i ≤ tariff r p i := by
  have : output ℓ 0 p i = 0 := by
    ext j k
    rw [output, image, Shape.val_inv_model]
    simp [mul_apply, Fintype.sum_sum_type, out_zero p hp]
  simpa [this] using charge_le ℓ 0 p i

/-! ### Output cost -/

variable {i}

local notation "𝓐" => Jet (ThetaLimit r.n) i F

/-- Encode pairs of jets into high output rows, with multiplier. -/
def encode (B : 𝓐) : (Bool → 𝓐) →ₗ[F] (HighOut r i → F) where
  toFun z j := Jet.coeff j.val.2.val (B * z j.val.1)
  map_add' := by intros; funext; simp [mul_add]
  map_smul' := by intros; funext; simp

theorem encode_apply (B : 𝓐) (z j) :
    encode B z j = Jet.coeff j.val.2.val (B * z j.val.1) := rfl

theorem encode_inj {B : 𝓐} (hB : IsUnit B) (hi : i < r.R) :
    Function.Injective (encode B) := by
  intro z z' e
  funext o
  apply hB.mul_right_inj.mp
  ext d hd
  exact congrFun e ⟨⟨o,⟨d,hd.trans hi.le⟩⟩,(high_iff r hi _).mpr hd⟩

variable {τ : F}

theorem ExactLiftAgreement.output_rank {s : r.JetRankData F i} {B : 𝓐}
    (hs : s.ExactLiftAgreement τ B h) (hτ : τ ≠ 0)
    (hi : i < r.R) (hp : p.picks .Out = false) :
    (output ℓ h p i).rank = finrank F ((s.screen τ ℓ p).map (encode B)) := by
  have E : (output ℓ h p i).col = encode B ∘ s.column τ ℓ p := by
    funext k j
    simp only [output, image, col_apply, submatrix_apply, mul_apply, id_eq,
      Function.comp_apply, column, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    rintro (o|u) _
    · rw [out_zero p hp, zero_mul, mul_zero]
    · rw [hs.entry hτ ℓ j.val ((high_iff r hi _).mp j.property) u, encode_apply, mul_comm]
  rw [rank_eq_finrank_span_cols, E, Set.range_comp, screen, Submodule.map_span]

/-! ### Accounting result -/

variable {s : r.JetRankData F (r.R - 1)} {A : Jet (ThetaLimit r.n) (r.R - 1) F}

theorem LiftAgreement.upper (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0)
    (hi : i < r.R) (hp : p.picks .Out = false) :
    charge ℓ h p i ≤ tariff r p i +
      finrank F ((s.trunc (Nat.le_sub_one_of_lt hi)).screen τ ℓ p) := by
  obtain ⟨h', he, hs⟩ := ha.strong hτ
  rw [he.eq_charge]
  apply (charge_le ..).trans
  rw [(hs.trunc (Nat.le_sub_one_of_lt hi)).output_rank ℓ p hτ hi hp]
  exact Nat.add_le_add_left (Submodule.finrank_map_le ..) _

theorem LiftAgreement.lower (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0)
    (hA : Jet.constant A ≠ 0)
    (hi : i < r.R) (hp : p.picks .Out = false) :
    finrank F ((s.trunc (Nat.le_sub_one_of_lt hi)).screen τ ℓ p) ≤ charge ℓ h p i := by
  obtain ⟨h', he, hs⟩ := ha.strong hτ
  rw [he.eq_charge]
  refine le_trans ?_ (output_le ..)
  have hB : IsUnit (Jet.trunc (Nat.le_sub_one_of_lt hi) (τ⁻¹ ^ r.R • A)) := by
    rw [Jet.isUnit_iff, Jet.constant_trunc, map_smul, smul_eq_mul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hτ)) hA
  rw [(hs.trunc _).output_rank ℓ p hτ hi hp]
  exact (Submodule.equivMapOfInjective _ (encode_inj hB hi) _).finrank_eq.le

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

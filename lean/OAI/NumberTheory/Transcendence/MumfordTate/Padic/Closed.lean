module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-!
# Closure of de Rham systems

`IsDeRham.tensorClosed` for systems over a number field.
Also `filteredPeriod_iff_FdRBD`: the column and row conditions
are exactly agreement of the Betti and de Rham filtrations
on the two sides of the comparison. The K-form of the Hodge
filtration and compatibility rely on the systems carrying
mixed Hodge structures.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Groups.RSys

noncomputable section

open Arith.Local Deep MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}
variable {p : Nat.Primes} {ι : qbar →+* Qpbar p}
variable {P : GL n (BD p)} {Q : GL m (BD p)}

/-! ### The K-form of the Hodge filtration -/

/-- Hodge filtration over K, scalar extending back correctly by
`IsMHS.vecSpan_FdRK`. -/
@[expose]
def FdRK (X : Sys K n) (i : ℤ) : Submodule K (n → K) :=
  vecLift (algebraMap K ℂ) (X.FdR RI.hod i)

lemma IsMHS.vecSpan_FdRK (hx : X.IsMHS RI.hod) (i : ℤ) :
    vecSpan (algebraMap K ℂ) (X.FdRK i) = X.FdR RI.hod i :=
  (hx.defined_FdR i).vecSpan_vecLift

omit [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m] in
lemma _root_.OAI.NumberTheory.Transcendence.Groups.vecSpan_vecTensor
    {F L : Type} [Field F] [Field L]
    (σ : F →+* L) (S : Submodule F (n → F)) (T : Submodule F (m → F)) :
    vecSpan σ (Submodule.map₂ vecTensor S T) =
      Submodule.map₂ vecTensor (vecSpan σ S) (vecSpan σ T) := by
  rw [Submodule.map₂_eq_span_image2, vecSpan_span, vecSpan_eq_span, vecSpan_eq_span,
    Submodule.map₂_span_span]
  apply congrArg
  ext
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(vecMap_vecTensor ..).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,vecMap_vecTensor ..⟩

lemma IsMHS.tens_FdRK (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod) (i : ℤ) :
    (X.tens Y).FdRK i = ⨆ j, Submodule.map₂ vecTensor (X.FdRK j) (Y.FdRK (i-j)) := by
  apply vecSpan_injective (algebraMap K ℂ)
  rw [(hx.tens hy).vecSpan_FdRK, hx.exhausts.tens_FdR hy.exhausts, convSub_def]
  simp_rw [vecSpan_iSup, vecSpan_vecTensor, hx.vecSpan_FdRK, hy.vecSpan_FdRK]

lemma IsMHS.dual_FdRK (hx : X.IsMHS RI.hod) (i : ℤ) :
    X.dual.FdRK i = dotPerp (X.FdRK (1-i)) := by
  apply vecSpan_injective (algebraMap K ℂ)
  rw [hx.dual.vecSpan_FdRK, hx.exhausts.dual_FdR, vecSpan_dotPerp, hx.vecSpan_FdRK]

lemma IsHom.strict_FdRK {f : Matrix m n ℂ} {D : Matrix m n K}
    (hf : X.IsHom Y f) (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod)
    (hd : D.map (algebraMap K ℂ) = X.dR Y f) (i : ℤ) :
    (X.FdRK i).map D.mulVecLin = Y.FdRK i ⊓ D.mulVecLin.range := by
  apply vecSpan_injective (algebraMap K ℂ)
  rw [vecSpan_map, hx.vecSpan_FdRK, vecSpan_inf, hy.vecSpan_FdRK, vecSpan_range, hd,
    FdR, FdR, ← dRSub_map, hf.strict_F hx.exhausts, ← dRSub_range]
  simp_rw [dRSub_eq_glSub, map_inf]

@[elab_as_elim]
lemma IsMHS.FdRK_induction_tens (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod)
    {i : ℤ} {motive : (n × m → K) → Prop} {z : n × m → K} (hz : z ∈ (X.tens Y).FdRK i)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (tensor : ∀ j, ∀ x ∈ X.FdRK j, ∀ y ∈ Y.FdRK (i-j), motive (vecTensor x y)) :
    motive z := by
  rw [hx.tens_FdRK hy] at hz
  refine Submodule.iSup_induction _ (motive := motive) hz (fun j v hv => ?_) zero add
  rw [Submodule.map₂_eq_span_image2] at hv
  suffices ∀ a : K, motive (a • v) by simpa only [one_smul] using this 1
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hv
    intro a
    beta_reduce
    rw [← map_smul]
    exact tensor j x hx _ (Submodule.smul_mem _ a hy)
  | zero => intro; rw [smul_zero]; exact zero
  | add _ _ _ _ h g => intro a; rw [smul_add]; exact add _ _ (h a) (g a)
  | smul _ _ _ h => intro; rw [smul_smul]; apply h

/-! ### Column test over K -/

variable [NumberField K]

@[expose]
def ColK (X : Sys K n) (p : Nat.Primes) (ι : qbar →+* Qpbar p) (P : GL n (BD p)) : Prop :=
  ∀ i, ∀ v ∈ X.FdRK i, ∀ a,
    ((P⁻¹).val *ᵥ vecMap (toBD K ι) v) a ∈ BD.fil p i

lemma IsMHS.mem_vecSpan_FdRK (hx : X.IsMHS RI.hod)
    (p : Nat.Primes) (ι : qbar →+* Qpbar p) (i : ℤ) (v : n → Qpbar p) :
    v ∈ vecSpan (emb K ι) (X.FdRK i) ↔ pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod i := by
  have : (pEmbedAlg p ι).comp (emb K ι) = algebraMap K ℂ :=
    RingHom.ext (pEmbedAlg_emb K ι)
  rw [← vecMap_mem_vecSpan_iff (pEmbedAlg p ι), vecSpan_vecSpan, this, hx.vecSpan_FdRK]
  rfl

lemma ColK.col (h : X.ColK p ι P) (hx : X.IsMHS RI.hod)
    (i : ℤ) (v : n → Qpbar p) (hv : pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod i) (a) :
    ((P⁻¹).val *ᵥ vecMap (algebraMap (Qpbar p) _) v) a ∈ BD.fil p i := by
  rw [← hx.mem_vecSpan_FdRK, vecSpan_eq_span] at hv
  induction hv using Submodule.span_induction with
  | mem _ hv => obtain ⟨x,hx,rfl⟩ := hv; exact h i x hx a
  | zero => simp
  | add _ _ _ _ x y => rw [map_add,mulVec_add]; exact Submodule.add_mem _ x y
  | smul c _ _ x =>
    rw [map_smulₛₗ,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    simpa only [zero_add] using BD.mul_fil ((BD.alg_fil c 0).mpr (.inl le_rfl)) x

lemma filteredPeriod_iff_colK (hx : X.IsMHS RI.hod) :
    X.FilteredPeriod p ι P ↔ X.ColK p ι P ∧ X.dual.ColK p ι (glDual P) := by
  constructor
  · refine fun h => ⟨h.col_K, ?_⟩
    intro i v hv a
    rw [glDual_inv_val, mulVec_transpose]
    apply h.row_K
    rw [FdRK, mem_vecLift, hx.exhausts.dual_FdR, mem_dotPerp] at hv
    exact hv
  · rintro ⟨h,g⟩
    refine ⟨h.col hx, fun i v hv a => ?_⟩
    have := g.col hx.dual i v (by rwa [hx.exhausts.dual_FdR, mem_dotPerp]) a
    rwa [glDual_inv_val, mulVec_transpose] at this

/-! ### Tensor operations -/

lemma ColK.tens (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod)
    (h : X.ColK p ι P) (g : Y.ColK p ι Q) :
    (X.tens Y).ColK p ι (glTens (P,Q)) := by
  intro i v hv a
  refine hx.FdRK_induction_tens hy hv ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, mulVec_add]
    exact Submodule.add_mem _ hx hy
  · intro j x hx y hy
    rw [glTens_inv_val, vecMap_vecTensor, kronecker_mulVec_vecTensor]
    have := BD.mul_fil (h _ _ hx a.1) (g _ _ hy a.2)
    rwa [add_sub_cancel] at this

lemma ColK.sum (h : X.ColK p ι P) (g : Y.ColK p ι Q) :
    (X.sum Y).ColK p ι (glSum (P,Q)) := by
  intro i v hv a
  rw [FdRK, mem_vecLift, sum_FdR, mem_sumSub] at hv
  rw [glSum_inv_val, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  cases a with
  | inl a => exact h i (v ∘ Sum.inl) hv.1 a
  | inr a => exact g i (v ∘ Sum.inr) hv.2 a

omit [NumberField K] in
lemma unit_FdRK (i : ℤ) :
    (unit K (RI K)).FdRK i = if i ≤ 0 then ⊤ else ⊥ := by
  apply vecSpan_injective (algebraMap K ℂ)
  rw [(unit_isMHS K RI.hod).vecSpan_FdRK, FdR, (unit_hasMHS K RI.hod).F_eq,
    MHS.unit, MHS.step_F, stepF, dRSub_eq_glSub]
  split <;> simp

lemma unit_colK :
    (unit K (RI K)).ColK p ι 1 := by
  intro i v hv a
  rw [inv_one, Units.val_one, one_mulVec]
  rw [unit_FdRK] at hv
  split at hv
  next hi => exact (BD.alg_fil _ _).mpr (.inl hi)
  · rw [show v = 0 from hv, map_zero]; exact Submodule.zero_mem _

namespace FilteredPeriod

lemma dual (hx : X.IsMHS RI.hod) (h : X.FilteredPeriod p ι P) :
    X.dual.FilteredPeriod p ι (glDual P) := by
  rw [filteredPeriod_iff_colK hx.dual, dual_dual, glDual_glDual, and_comm]
  exact (filteredPeriod_iff_colK hx).mp h

lemma sum (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod)
    (h : X.FilteredPeriod p ι P) (g : Y.FilteredPeriod p ι Q) :
    (X.sum Y).FilteredPeriod p ι (glSum (P,Q)) := by
  rw [filteredPeriod_iff_colK (hx.sum hy), dual_sum, glDual_glSum]
  rw [filteredPeriod_iff_colK hx] at h
  rw [filteredPeriod_iff_colK hy] at g
  exact ⟨h.1.sum g.1, h.2.sum g.2⟩

lemma tens (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod)
    (h : X.FilteredPeriod p ι P) (g : Y.FilteredPeriod p ι Q) :
    (X.tens Y).FilteredPeriod p ι (glTens (P,Q)) := by
  rw [filteredPeriod_iff_colK (hx.tens hy), dual_tens, glDual_glTens]
  rw [filteredPeriod_iff_colK hx] at h
  rw [filteredPeriod_iff_colK hy] at g
  exact ⟨h.1.tens hx hy g.1, h.2.tens hx.dual hy.dual g.2⟩

end FilteredPeriod

omit [NumberField K] in
lemma unit_ppD : (unit K (RI K)).ppD p ι = 1 :=
  ppD_eq _ _ _ (by rw [map_one, unit_pp])

namespace IsDeRham

lemma unit : (RSys.unit K (RI K)).IsDeRham := by
  refine mk' etale_unit (unit_isMHS ..) (fun _ _ => 1) ?_ ?_ ?_ ?_
  · intro p ι; rw [unit_pp, map_one]
  · intro p ι
    rw [filteredPeriod_iff_colK (unit_isMHS ..), dual_unit, map_one]
    exact ⟨unit_colK, unit_colK⟩
  · intro p ι σ; rw [unit_rhoAdic, map_one, one_mul]
  · intro p ι g; rw [map_one]

omit [NumberField K] in
lemma sum_ppD (hx : X.IsDeRham) (hy : Y.IsDeRham) (p ι) :
    (X.sum Y).ppD p ι = glSum (X.ppD p ι, Y.ppD p ι) :=
  ppD_eq _ _ _ (by rw [map_glSum, hx.map_ppD, hy.map_ppD, sum_pp])

lemma sum (hx : X.IsDeRham) (hy : Y.IsDeRham) : (X.sum Y).IsDeRham where
  etale := hx.etale.sum hy.etale
  mhs := hx.mhs.sum hy.mhs
  map_ppD p ι := by rw [hx.sum_ppD hy, map_glSum, hx.map_ppD, hy.map_ppD, sum_pp]
  filtered p ι := by
    rw [hx.sum_ppD hy]
    exact (hx.filtered ..).sum hx.mhs hy.mhs (hy.filtered ..)
  pre p ι σ := by
    rw [hx.sum_ppD hy, hx.pre, hy.pre, hx.sum_ppD hy, hx.etale.sum_rhoAdic hy.etale, map_glSum,
      ← _root_.map_mul]
    rfl
  post p ι g := by rw [hx.sum_ppD hy, hx.post, hy.post, hx.sum_ppD hy, map_glSum]

omit [NumberField K] in
lemma tens_ppD (hx : X.IsDeRham) (hy : Y.IsDeRham) (p ι) :
    (X.tens Y).ppD p ι = glTens (X.ppD p ι, Y.ppD p ι) :=
  ppD_eq _ _ _ (by rw [map_glTens, hx.map_ppD, hy.map_ppD, tens_pp])

lemma tens (hx : X.IsDeRham) (hy : Y.IsDeRham) : (X.tens Y).IsDeRham where
  etale := hx.etale.tens hy.etale
  mhs := hx.mhs.tens hy.mhs
  map_ppD p ι := by rw [hx.tens_ppD hy, map_glTens, hx.map_ppD, hy.map_ppD, tens_pp]
  filtered p ι := by
    rw [hx.tens_ppD hy]
    exact (hx.filtered ..).tens hx.mhs hy.mhs (hy.filtered ..)
  pre p ι σ := by
    rw [hx.tens_ppD hy, hx.pre, hy.pre, hx.tens_ppD hy, hx.etale.tens_rhoAdic hy.etale, map_glTens,
      ← _root_.map_mul]
    rfl
  post p ι g := by rw [hx.tens_ppD hy, hx.post, hy.post, hx.tens_ppD hy, map_glTens]

omit [NumberField K] in
lemma dual_ppD (hx : X.IsDeRham) (p ι) :
    X.dual.ppD p ι = glDual (X.ppD p ι) :=
  ppD_eq _ _ _ (by rw [map_glDual, hx.map_ppD, dual_pp])

lemma dual (hx : X.IsDeRham) : X.dual.IsDeRham where
  etale := hx.etale.dual
  mhs := hx.mhs.dual
  map_ppD p ι := by rw [hx.dual_ppD, map_glDual, hx.map_ppD, dual_pp]
  filtered p ι := by rw [hx.dual_ppD]; exact (hx.filtered ..).dual hx.mhs
  pre p ι σ := by
    rw [hx.dual_ppD, hx.pre, hx.dual_ppD, hx.etale.dual_rhoAdic, map_glDual, _root_.map_mul]
  post p ι g := by rw [hx.dual_ppD, hx.post, hx.dual_ppD, map_glDual]

end IsDeRham

/-! ### Passing to a subobject -/

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
private lemma minj_of_map {F : Type} [Field F] (σ : F →+* ℂ) (A : Matrix m n F)
    (h : Function.Injective (A.map σ).mulVec) : Function.Injective A.mulVec :=
  fun _ _ e => vecMap_injective σ <| h (by rw [← vecMap_mulVec, ← vecMap_mulVec, e])

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
private lemma mulVec_mem (A : Matrix m n ℚ) {v : n → BD p} {i}
    (hv : ∀ a, v a ∈ BD.fil p i) (b) :
    (A.map (algebraMap ℚ (BD p)) *ᵥ v) b ∈ BD.fil p i := by
  refine Submodule.sum_mem _ fun a _ => ?_
  have h : algebraMap ℚ (BD p) (A b a) ∈ BD.fil p 0 := by
    rw [show algebraMap ℚ (BD p) =
      (algebraMap (Qpbar p) _).comp (algebraMap ℚ _) from Subsingleton.elim _ _]
    exact (BD.alg_fil _ _).mpr (.inl le_rfl)
  simpa only [zero_add, Matrix.map_apply] using BD.mul_fil h (hv a)

lemma FilteredPeriod.of_mono
    (hx : X.IsMHS RI.hod) (hy : Y.IsMHS RI.hod) (h : Y.FilteredPeriod p ι Q)
    (B : Matrix m n ℚ) (D : Matrix m n K) (hb : Function.Injective B.mulVec)
    (hd : ∀ i, X.FdRK i = (Y.FdRK i).comap D.mulVecLin)
    (comm : D.map (toBD K ι) * P.val = Q.val * B.map (algebraMap ℚ _)) :
    X.FilteredPeriod p ι P := by
  rw [filteredPeriod_iff_colK hx]
  rw [filteredPeriod_iff_colK hy] at h
  constructor
  · obtain ⟨A,hA⟩ := minj_iff_leftInverse.mp hb
    have e : A.map (algebraMap ℚ _) * (Q⁻¹).val * D.map (toBD K ι) = (P⁻¹).val := by
      rw [← Matrix.mul_one (D.map _), ← P.mul_inv, ← Matrix.mul_assoc (D.map _), comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ Q.val,
        Units.inv_mul, Matrix.mul_one, ← Matrix.map_mul, hA,
        Matrix.map_one _ (map_zero _) (_root_.map_one _), Matrix.one_mul]
    intro i v hv a
    rw [hd] at hv
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, ← vecMap_mulVec]
    exact mulVec_mem A (h.1 _ _ hv) a
  · intro i v hv a
    rw [hx.dual_FdRK, hd, dotPerp_comap, ← hy.dual_FdRK] at hv
    obtain ⟨v,hv,rfl⟩ := hv
    rw [glDual_inv_val, mulVecLin_apply, vecMap_mulVec, mulVec_mulVec, transpose_map,
      ← transpose_mul, comm, transpose_mul, ← mulVec_mulVec, ← glDual_inv_val,
      ← transpose_map]
    exact mulVec_mem Bᵀ (h.2 _ _ hv) a

omit [NumberField K] in
private lemma pp_lift {R : Matrix n n (BD p)}
    (h : R.map (pEmbed p ι) = (X.pp p ι).val) :
    (X.ppD p ι).val = R := by
  have u : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply _root_.mt (map_eq_zero (pEmbed p ι)).mpr
    change (pEmbed p ι).mapMatrix R = _ at h
    rw [RingHom.map_det, h]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (X.pp p ι).isUnit).ne_zero
  rw [ppD_eq X p ι (P := u.unit) (Units.ext h)]
  rfl

namespace IsDeRham

lemma mono (hy : Y.IsDeRham) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Function.Injective f.mulVec) : X.IsDeRham := by
  obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp hf.rat
  obtain ⟨D,hD⟩ := isRationalPoint_matrix_iff_range.mp hf.rat_dR
  have hdi : Function.Injective D.mulVecLin := minj_of_map (algebraMap K ℂ) D
    (by rwa [hD, minj_dR])
  obtain ⟨L,hL⟩ := minj_iff_leftInverse (A := D) |>.mp hdi
  have et := Etale.tensorClosed.mono hy.etale hf hi
  have mhs := (tensorClosed_isMHS K RI.hod).mono hy.mhs hf hi
  -- Lift by an explicit sandwich formula.
  have lm (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
      (L.map (toBD K ι) * (Y.ppD p ι).val * B.map (algebraMap ℚ _)).map (pEmbed p ι)
        = (X.pp p ι).val := by
    have e : pEmbed p ι ∘ toBD K ι = algebraMap K ℂ := funext (pEmbed_toBD K ι)
    rw [Matrix.map_mul, Matrix.map_mul, map_map_rat, hy.ppD_val, Matrix.map_map, e,
      Matrix.mul_assoc, ← hf.pp_comm, ← hD, ← Matrix.mul_assoc, ← Matrix.map_mul, hL,
      Matrix.map_one _ (map_zero _) (_root_.map_one _), Matrix.one_mul]
  have val (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
      (X.ppD p ι).val.map (pEmbed p ι) = (X.pp p ι).val := by rw [pp_lift (lm p ι), lm]
  refine ⟨et,mhs,fun p ι => Units.ext (val p ι), ?_, ?_, ?_⟩
  · intro p ι
    apply FilteredPeriod.of_mono mhs hy.mhs (hy.filtered p ι) B D (minj_of_map _ B hi)
    · intro i
      apply Submodule.map_injective_of_injective hdi
      rw [hf.strict_FdRK mhs hy.mhs hD, Submodule.map_comap_eq, inf_comm]
    · apply Matrix.map_injective (pEmbed p ι).injective
      beta_reduce
      rw [Matrix.map_mul, Matrix.map_mul, map_map_rat, val, hy.ppD_val, Matrix.map_map,
        show pEmbed p ι ∘ toBD K ι = algebraMap K ℂ from funext (pEmbed_toBD K ι),
        hD, hf.pp_comm]
  · intro p ι σ
    apply Units.ext
    rw [pp_lift (lm p _), toBD_pre, hy.pre, Units.val_mul, Units.val_mul,
      pp_lift (lm p ι)]
    have t := congrArg (fun A => A.map (algebraMap ℚ_[p] (BD p)))
      (hf.rhoAdic_comm et hy.etale p σ)
    rw [Matrix.map_mul, Matrix.map_mul, map_map_rat] at t
    simp only [Matrix.mul_assoc]
    exact congrArg (fun z => L.map (toBD K ι) * ((Y.ppD p ι).val * z)) t.symm
  · intro p ι g
    apply Units.ext
    change _ = (X.ppD p ι).val.map (BD.act g).toRingHom
    have e : (BD.act g).toRingHom ∘ toBD K ι = toBD K (g.toRingHom.comp ι) :=
      funext fun _ => (toBD_post K ι g _).symm
    rw [pp_lift (lm p _), hy.post, pp_lift (lm p ι), Matrix.map_mul, Matrix.map_mul,
      map_map_rat, Matrix.map_map, e]
    rfl

/-- The class of compatible filtered de Rham systems is tensor closed,
including arbitrary subquotients. -/
theorem tensorClosed : Pred.TensorClosed (@IsDeRham K) :=
  .of_mono unit
    (fun _ _ _ _ _ _ _ _ => sum)
    (fun _ _ _ _ _ _ _ _ => tens)
    (fun _ _ _ _ => dual)
    (fun _ _ _ _ _ _ _ _ _ h => mono h)

lemma subquotient (hy : Y.IsDeRham) (h : X.Subquotient Y) : X.IsDeRham :=
  tensorClosed.subquotient hy h

end IsDeRham

/-! ### Equality of the two filtrations -/

/-- Filtration on the de Rham side of the comparison, after extending
scalars from K to the filtered period field. -/
@[expose]
def FdRBD (X : Sys K n) (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (i : ℤ) : Submodule (BDPlus p) (n → BD p) :=
  Submodule.span _ {y | ∃ (j : ℤ), ∃ v ∈ X.FdRK j, ∃ c ∈ BD.fil p (i-j),
    y = c • vecMap (toBD K ι) v}

omit [NumberField K] in
/-- The coevaluation tensor lies in F⁰. -/
lemma coev_FdRK (X : Sys K n) :
    (fun a : n × n => if a.1 = a.2 then 1 else 0) ∈ (X.tens X.dual).FdRK 0 := by
  let v : n × n → ℂ := fun a => if a.1 = a.2 then 1 else 0
  have fixed (A : GL n ℂ) : (glTens (A,glDual A)).val *ᵥ v = v := by
    rw [glTens_val, glDual_val]
    ext ⟨i,j⟩
    simpa [mulVec,dotProduct,Fintype.sum_prod_type,v,Matrix.mul_apply,Matrix.one_apply] using
      congrArg (fun M => M i j) A.mul_inv
  refine ⟨v, hodgePiece_le_F _ _ (0,0) (mem_hodgePiece.mpr fun t => ?_), ?_⟩
  · simp only [hodgeChar_apply, zpow_zero, one_mul, one_smul]
    exact fixed (X.T _)
  · refine (fixed X.P).trans ?_
    ext
    simp [v, apply_ite (algebraMap K ℂ)]

lemma FilteredPeriod.FdRBD_of_fil (hx : X.IsMHS RI.hod)
    (h : X.FilteredPeriod p ι P)
    {i : ℤ} {y : n → BD p} (hy : ∀ a, y a ∈ BD.fil p i) :
    P.val *ᵥ y ∈ X.FdRBD p ι i := by
  -- Apply coevaluation to P y; decompose coevaluation into pure
  -- tensors in F^j ⊗ F^{-j}. Use the row condition of filteredness.
  let M (z : n × n → K) := Matrix.of fun a b => toBD K ι (z (a,b))
  have hid : M (fun a => if a.1 = a.2 then 1 else 0) = 1 := by
    ext
    simp [M, apply_ite (toBD K ι), Matrix.one_apply]
  rw [← one_mulVec (P.val *ᵥ y), ← hid]
  refine hx.FdRK_induction_tens hx.dual (coev_FdRK X) ?_ ?_ ?_
  · rw [show M 0 = 0 from Matrix.ext fun _ _ => map_zero (toBD K ι), zero_mulVec]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [show M (a+b) = M a + M b from Matrix.ext fun _ _ => map_add (toBD K ι) _ _,
      add_mulVec]
    exact Submodule.add_mem _ ha hb
  · intro j v hv w hw
    have row := ((filteredPeriod_iff_colK hx).mp h).2 _ _ hw
    rw [glDual_inv_val, mulVec_transpose] at row
    have e : M (vecTensor v w) =
        vecMulVec (vecMap (toBD K ι) v) (vecMap (toBD K ι) w) :=
      Matrix.ext fun _ _ => _root_.map_mul (toBD K ι) _ _
    rw [e, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_mulVec]
    refine Submodule.subset_span ⟨j,v,hv,_,?_,rfl⟩
    rw [show i-j = (0-j)+i by omega]
    exact Submodule.sum_mem _ fun a _ => BD.mul_fil (row a) (hy a)

lemma deepFil_of_FdRBD (P : GL n (BD p)) {i : ℤ} {y}
    (hy : P.val *ᵥ y ∈ X.FdRBD p ι i) : y ∈ X.deepFil p ι P i := by
  rw [← one_mulVec y, ← P.inv_mul, ← mulVec_mulVec]
  generalize P.val *ᵥ y = z at hy ⊢
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨j,v,hv,c,hc,rfl⟩ := hz
    have e : pEmbedAlg p ι ∘ (emb K ι ∘ v) = vecMap (algebraMap K ℂ) v :=
      funext fun _ => pEmbedAlg_emb K ι _
    rw [mulVec_smul]
    exact deepFil_mem (v := emb K ι ∘ v) P (by rw [e]; exact hv) hc
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [mulVec_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ _ h

lemma FilteredPeriod.deepFil_iff (hx : X.IsMHS RI.hod)
    (h : X.FilteredPeriod p ι P) (i y) :
    y ∈ X.deepFil p ι P i ↔ ∀ a, y a ∈ BD.fil p i :=
  ⟨h.deepFil_le, fun hy => deepFil_of_FdRBD _ (h.FdRBD_of_fil hx hy)⟩

theorem filteredPeriod_iff_FdRBD (hx : X.IsMHS RI.hod) :
    X.FilteredPeriod p ι P ↔
      ∀ i y, P.val *ᵥ y ∈ X.FdRBD p ι i ↔ ∀ a, y a ∈ BD.fil p i := by
  refine ⟨fun h i y => ⟨fun hy => h.deepFil_le (deepFil_of_FdRBD _ hy),
    h.FdRBD_of_fil hx⟩, fun h => ?_⟩
  have c : X.ColK p ι P := by
    intro i v hv
    apply (h i _).mp
    rw [mulVec_mulVec, P.mul_inv, one_mulVec]
    refine Submodule.subset_span ⟨i,v,hv,1,?_,(one_smul ..).symm⟩
    rw [sub_self, BD.fil_zero]
    exact ⟨1,map_one _⟩
  refine FilteredPeriod.mk_span (c.col hx) fun a => deepFil_of_FdRBD _ ((h 0 _).mpr ?_)
  intro b
  rw [Pi.single_apply]
  split
  · exact (BD.fil_zero _).mpr ⟨1,map_one _⟩
  · exact Submodule.zero_mem _

end
end OAI.NumberTheory.Transcendence.Groups.RSys

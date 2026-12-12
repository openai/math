module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank
import OAI.NumberTheory.Transcendence.MumfordTate.F.Spectral
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-!
# Codimension of a moment jet section

For a tuple of length `n` and multiplicity ratio `M`, choose the degree cutoff `d =
degree n M`. Under the transcendence degree and transversality hypotheses, the section
at order `M * d` misses at least a fraction `1 / mulGap n` of the ambient dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module
open Fintype (card)

variable {ι J R K F : Type*} [Fintype ι] [Fintype J] [Fintype R] [Field K] [Field F]

private lemma extend [DecidableEq ι] [DecidableEq (J ⊕ R)]
    (cardR : card J + card R = card ι)
    {A : Matrix ι J F}
    (inj : Function.Injective A.mulVecLin)
    {V : Submodule F (ι → F)}
    (sup : A.mulVecLin.range ⊔ V = ⊤) :
    ∃ (B : Matrix ι R F) (C : Matrix (J ⊕ R) ι F),
      A.fromCols B * C = 1 ∧ C * A.fromCols B = 1 ∧
      ∀ j, A.fromCols B *ᵥ Pi.single (.inr j) 1 ∈ V := by
  obtain ⟨W, sub, hc⟩ := (codisjoint_iff.mpr sup).symm.exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi, finrank_pi] at dim
  obtain ⟨B, hB⟩ := MumfordTate.F.exists_range W (show finrank F W ≤ card R by omega)
  obtain ⟨C, hC⟩ := (A.fromCols B).mulVecLin.exists_rightInverse_of_surjective
    (by rw [range_fromCols,hB,hc.symm.sup_eq_top])
  have one : A.fromCols B * LinearMap.toMatrix' C = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact hC
  refine ⟨B, _, one, (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by simpa))).mpr one, fun j => ?_⟩
  classical
  apply sub
  rw [mulVec_single_one, ← hB]
  exact ⟨_, mulVec_single_one B j⟩

private lemma cardLower {u n : ℕ} (h : card J ≤ n) :
    u ^ card J ≤ card (Mon J ((n+1)*u)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (card J))
  rw [Mon.card,← Nat.descFactorial_eq_factorial_mul_choose]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)) ?_
  rw [← mul_pow]
  refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right u
    (show card J ≤ n+1 by omega)).trans (by omega)) _

private lemma finrank_low {l d : ℕ} (h : l ≤ d) :
    card (Mon J l) ≤ finrank F (low J F d l) := by
  let r : low J F d l →ₗ[F] Mon J l → F :=
    LinearMap.pi fun a => (LinearMap.proj ⟨a.val,a.le.trans h⟩).comp (low J F d l).subtype
  suffices Function.Surjective r by simpa using LinearMap.finrank_le_finrank_of_surjective this
  intro v
  let w := fun a : Mon J d => if ha : a.val.degree ≤ l then v ⟨a.val,ha⟩ else 0
  refine ⟨⟨w,fun a ha => dite_eq_right (not_le_of_gt ha)⟩, ?_⟩
  ext a
  change w _ = _
  exact dite_eq_left a.le

def extent (n M : ℕ) : ℕ :=
  2 * ((2*M + 2) * (n + 1)) ^ (n-1)

lemma extent_pos (n M : ℕ) : 0 < extent n M := by unfold extent; positivity

def radius (n M : ℕ) : ℕ := (n+1)*extent n M

def degree (n M : ℕ) : ℕ := 2*radius n M

lemma degree_pos (n M : ℕ) : 0 < degree n M := by
  unfold degree radius; have := extent_pos n M; positivity

private lemma upper {n : ℕ} (hn : 0 < n) (M : ℕ) :
    2*(M*degree n M + radius n M + 1)^(n-1) ≤ (extent n M)^n := by
  let u := extent n M
  have hu : 1 ≤ radius n M := Nat.mul_pos (Nat.succ_pos _) (extent_pos n M)
  calc
    _ ≤ 2*((2*M + 2)*(n+1) * u)^(n-1) := by
      gcongr
      calc
        _ ≤ M*degree n M + radius n M + radius n M := by gcongr
        _ = _ := by dsimp only [degree,radius,u]; ring
    _ = u * u^(n-1) := by rw [mul_pow, ← mul_assoc]; rfl
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hn]

def mulGap (n : ℕ) : ℕ :=
  2 * (2*n + 3) ^ n

lemma mulGap_pos (n : ℕ) : 0 < mulGap n := by unfold mulGap; positivity

private lemma conclude {n M : ℕ} (hn : card J ≤ n)
    (V : Submodule F (Mon J (degree n M) → F))
    (h : 2 * finrank F ↥(low J F (degree n M) (radius n M) ⊓ V) ≤ extent n M ^ card J) :
    card (Mon J (degree n M)) ≤
      mulGap n * (card (Mon J (degree n M)) - finrank F V) := by
  let L := low J F (degree n M) (radius n M)
  have tl : extent n M ^ card J ≤ finrank F L :=
    (cardLower hn).trans (finrank_low (show radius n M ≤ degree n M by unfold degree; omega))
  have count := Submodule.finrank_sup_add_finrank_inf_eq L V
  have full := (L ⊔ V).finrank_le
  rw [finrank_pi] at full
  have half : extent n M ^ card J ≤ 2*(card (Mon J (degree n M)) - finrank F V) := by
    change 2 * finrank F ↥(L ⊓ V) ≤ _ at h
    omega
  calc
    _ ≤ (degree n M + 1)^card J := Mon.card_le ..
    _ ≤ ((2*n + 3) * extent n M) ^ card J := by
      gcongr
      calc
        _ ≤ degree n M + extent n M := Nat.add_le_add_left (extent_pos n M) _
        _ = _ := by dsimp only [degree,radius]; ring
    _ ≤ _ := by
      rw [mul_pow,mulGap,mul_comm 2 (_^n),mul_assoc]
      gcongr

variable [CharZero K] [CharZero F]

/-- The preimage of the order-`m` logarithmic jet along the plane `z + Q * v` after
scalar extension from `K` to `F`. -/
def planeJet (i : K →+* F) (y z : ι → K) (Q : Matrix ι J F)
    (d m : ℕ) : Submodule F (Mon J d → F) :=
  sectionJet (vecSpan i (jet d y z m)) (vecMap i z) Q

/-- The jet gap. -/
theorem jet_gap (i : K →+* F) (y z : ι → K) (tr : Algebra.trdeg ℚ K < card ι)
    (Q : Matrix ι J F) (inj : Function.Injective Q.mulVecLin)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (M : ℕ) :
    let d := degree (card ι) M
    card (Mon J d) ≤ mulGap (card ι) * (card (Mon J d) - finrank F (planeJet i y z Q d (M*d))) := by
  intro d
  let n := card ι
  have hn : 0 < n := Nat.cast_pos.mp (bot_le.trans_lt tr)
  have hr : Algebra.trdeg ℚ K ≤ ((n-1 : ℕ) : Cardinal) := by
    rwa [← Cardinal.lt_natCast_add_one_iff, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have jc : card J ≤ n := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  apply conclude jc
  classical
  let R := Fin (n-card J)

  have cardR : card J + card R = n := by simpa [R] using Nat.add_sub_of_le jc
  let : LinearOrder (J ⊕ R) := linearOrderOfSTO WellOrderingRel
  let : DecidableEq (J ⊕ R) := LinearOrder.toDecidableEq
  obtain ⟨B,C,inv₁,inv₂,dir⟩ := extend cardR inj sup
  have h := count (d:=d) (fun k => vecSpan i (jet d y z k))
    (fun _ _ le => vecSpan_mono i (jet_mono le))
    (vecMap i y) (vecMap i z) (fun _ D _ => nabla_mem_vecSpanJet i D)
    Q B C inv₁ inv₂ dir (l:=radius n M) le_rfl (M*d)
  rw [finrank_vecSpan] at h
  let V := low J F d (radius n M) ⊓ planeJet i y z Q d (M*d)
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (extent_pos n M) (card R))
  calc
    _ ≤ 2 * finrank F V * card (Mon R (radius n M)) :=
      Nat.mul_le_mul_left _ (cardLower (by omega))
    _ ≤ 2 * (M*d + radius n M + 1)^(n-1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h.trans (jet_width hr ..))
    _ ≤ extent n M ^ n := upper hn M
    _ = _ := by rw [← pow_add,cardR]

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

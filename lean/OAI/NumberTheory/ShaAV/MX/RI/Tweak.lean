module
public import OAI.NumberTheory.ShaAV.MX.RI.CRT
import OAI.NumberTheory.ShaAV.MX.RI.Joint

/-!
# Global right inverse tweak

We have

* a source matrix `A` with short right inverse `D`,
* a finite family of target matrices `B t` with local integral
  right inverses at specified primes.

Replace `D` with

  D + (1 − D A) Z,

still a right inverse to `A`. Choose `Z` so that for each target
the composition has unit determinant at all the required primes.
This is a specialization as in the global specialization lemma.
Local witnesses exist by the joint nonsingularity lemma.
-/

namespace SAV.MX.RI

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Matrix

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
variable {K : Amb} {A : Matrix ι κ ℂ} {D : Matrix κ ι ℂ}

/-- No need for an additional count of rows when we have a right inverse. -/
private lemma card_le (h : A * D = 1) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hl : Function.LeftInverse A.mulVecLin D.mulVecLin := by
    intro x
    change A *ᵥ D *ᵥ x = x
    rw [mulVec_mulVec, h, one_mulVec]
  simpa using LinearMap.finrank_le_finrank_of_injective hl.injective

private lemma det_product_mem {B : Matrix ι κ ℂ} {Z : Matrix κ ι ℂ}
    (hB : ∀ i k, B i k ∈ K) (hZ : ∀ k i, Z k i ∈ K) :
    (B * Z).det ∈ K := by
  rw [det_apply']
  apply K.sum_mem
  intro σ _
  refine K.mul_mem (K.intCast_mem _) (K.prod_mem fun i _ ↦ ?_)
  rw [mul_apply]
  exact K.sum_mem fun k _ ↦ K.mul_mem (hB _ k) (hZ _ _)

variable {a c : ℝ} {S : Set Nat.Primes}

private lemma cost [DecidableEq κ] (ha : 1 ≤ a) (hc : c ≤ a)
    (hk : (Fintype.card κ : ℝ) ≤ Real.exp a)
    (hA : Affordable K S a A) (h : A * D = 1) (hD : Affordable K S a D)
    {Z : Matrix κ ι ℂ} (hZ : Affordable K ∅ c Z) :
    Affordable K S (7*a) (D + (1 - D*A) * Z) := by
  have hi : (Fintype.card ι : ℝ) ≤ Real.exp a := le_trans (by exact_mod_cast card_le h) hk
  have hp := (Affordable.one.mono (by linarith)).sub (hD.mul hA hi)
  have hz := hp.mul ((hZ.scale le_rfl (Set.empty_subset _)).mono hc) hk
  exact ((hD.mono (by linarith)).add hz).mono (by linarith)

variable [NumberField K] {P : Set Nat.Primes} {τ : Type} [Fintype τ]

public lemma tweak (B : τ → Matrix ι κ ℂ)
    (hp : Price K P c) (hw : Wide K P (Fintype.card τ))
    (hP : ∀ p ∈ P, p ∉ S)
    (ha : 1 ≤ a) (hc : c ≤ a) (hk : (Fintype.card κ : ℝ) ≤ Real.exp a)
    (hA : Affordable K S a A) (hri : HasRI (Short K S a) A)
    (hB : ∀ t i k, B t i k ∈ K)
    (hl : ∀ t p, p ∈ P → ∀ v : Pad p,
      IntAt (.fin v) (B t) ∧ HasRI (fun z ↦ (World.fin v).v z ≤ 1) (B t)) :
    ∃ R, Affordable K S (7*a) R ∧ A * R = 1 ∧
      ∀ t p, p ∈ P → ∀ v : Pad p, ‖v (B t * R).det‖ = 1 := by
  classical
  obtain ⟨D,h,hD⟩ := hri
  change Affordable K S a D at hD
  have hwit (s : Spot K P) (t : τ) :
      ∃ Z, IntAt s.w Z ∧ 1 ≤ s.w.v (B t * D + B t * (1 - D*A) * Z).det := by
    have hs := hP s.p s.mem
    obtain ⟨Z,hZ,haz,hbz⟩ := joint_local ⟨D,h,hD.intAt s.v hs⟩
      (hA.intAt _ hs) (hl t _ s.mem s.v).2
    refine ⟨Z,hZ,?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, haz, Matrix.mul_one, add_sub_cancel]
    exact hbz
  obtain ⟨Z,hZ,hd⟩ := global_specialization
    (fun t ↦ B t * D) (fun t ↦ B t * (1 - D*A)) hp hw hwit
  let R := D + (1 - D*A) * Z
  have hR := cost ha hc hk hA h hD hZ
  refine ⟨R,hR,?_,fun t p hmem v ↦ ?_⟩
  · unfold R
    rw [Matrix.mul_add, h, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, h, Matrix.one_mul, sub_self, Matrix.zero_mul, add_zero]
  · obtain ⟨e,he,hv⟩ := exists_rep K v
    have hr : (B t * R).det ∈ K := det_product_mem (hB t) (fun k i ↦ (hR k i).mem)
    rw [hv _ hr, ← World.v_fin]
    apply le_antisymm ((hl t p hmem e).1.mul (hR.intAt e (hP _ hmem))).det
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    exact hd ⟨p,hmem,e,he⟩ t

end SAV.MX.RI

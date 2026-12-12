module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.DimensionRatio
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.NormBound
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic

/-!
# One-sided inverses at bounded cost

`BoundedSurj w X Y M r`: between peer registers, M costs at most r and
admits a right inverse also costing at most r. This will ensure
push on lattices sends the origin within r of the origin; in particular
there will be no issue with forming the image on the principal component.

`BoundedInj`: dually, for pull.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- A split surjection of bounded cost both ways. -/
structure BoundedSurj (w : ThermalScale ι) (X Y : Reg ι) (M : Mats Y.toFrame X) (r : ℝ) : Prop where
  peer : ComparableDims w X Y
  fare : Fare w M r
  has_right : ∃ N : Mats X.toFrame Y, (∀ i, M i * N i = 1) ∧ Fare w N r

/-- A split injection of bounded cost both ways. -/
structure BoundedInj (w : ThermalScale ι) (X Y : Reg ι) (M : Mats Y.toFrame X) (r : ℝ) : Prop where
  peer : ComparableDims w X Y
  fare : Fare w M r
  has_left : ∃ N : Mats X.toFrame Y, (∀ i, N i * M i = 1) ∧ Fare w N r

variable {w : ThermalScale ι} {X Y Z T : Reg ι} {M : Mats Y.toFrame X} {r s : ℝ}

lemma BoundedSurj.conjTranspose (h : BoundedSurj w X Y M r) :
    BoundedInj w Y X (fun i => (M i)ᴴ) r := by
  obtain ⟨N,hN,hF⟩ := h.has_right
  exact ⟨h.peer.symm, h.fare.conjTranspose, (fun i => (N i)ᴴ),
    fun i => by rw [← conjTranspose_mul, hN, conjTranspose_one], hF.conjTranspose⟩

lemma BoundedInj.conjTranspose (h : BoundedInj w X Y M r) :
    BoundedSurj w Y X (fun i => (M i)ᴴ) r := by
  obtain ⟨N,hN,hF⟩ := h.has_left
  exact ⟨h.peer.symm, h.fare.conjTranspose, (fun i => (N i)ᴴ),
    fun i => by rw [← conjTranspose_mul, hN, conjTranspose_one], hF.conjTranspose⟩

namespace BoundedSurj

lemma surj (h : BoundedSurj w X Y M r) (i) : Surj (M i) := by
  obtain ⟨N,hN,_⟩ := h.has_right
  exact fun y => ⟨N i *ᵥ y, by rw [mulVec_mulVec, hN, one_mulVec]⟩

lemma mono (h : BoundedSurj w X Y M r) (e : r ≤ s) : BoundedSurj w X Y M s := by
  obtain ⟨N,hN,hF⟩ := h.has_right
  exact ⟨h.peer, h.fare.mono e, N, hN, hF.mono e⟩

lemma one : BoundedSurj w X X (fun _ => 1) 0 :=
  ⟨.refl _, .one, (fun _ => 1), fun _ => Matrix.mul_one _, .one⟩

lemma trans (h : BoundedSurj w X Y M r) {N} (k : BoundedSurj w Y Z N s) :
    BoundedSurj w X Z (fun i => N i * M i) (r+s) := by
  obtain ⟨M',hM,hF⟩ := h.has_right
  obtain ⟨N',hN,hG⟩ := k.has_right
  refine ⟨h.peer.trans k.peer, ?_, (fun i => M' i * N' i), ?_, hF.mul hG⟩
  · rw [add_comm]; exact k.fare.mul h.fare
  · intro i
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M i), hM, Matrix.one_mul, hN]

lemma kron (h : BoundedSurj w X Y M r) {N} (k : BoundedSurj w Z T N s) :
    BoundedSurj w (X.prod Z) (Y.prod T) (fun i => M i ⊗ₖ N i) (r+s) := by
  obtain ⟨M',hM,hF⟩ := h.has_right
  obtain ⟨N',hN,hG⟩ := k.has_right
  refine ⟨h.peer.prod k.peer, h.fare.kron k.fare, (fun i => M' i ⊗ₖ N' i), ?_, hF.kron hG⟩
  intro i
  rw [← mul_kronecker_mul, hM, hN, one_kronecker_one]

lemma blocks (h : BoundedSurj w X Y M r) {N} (k : BoundedSurj w Z T N r) :
    BoundedSurj w (X.sum Z) (Y.sum T) (fun i => fromBlocks (M i) 0 0 (N i)) r := by
  obtain ⟨M',hM,hF⟩ := h.has_right
  obtain ⟨N',hN,hG⟩ := k.has_right
  refine ⟨h.peer.sum k.peer, h.fare.fromBlocks .zero .zero k.fare,
    (fun i => fromBlocks (M' i) 0 0 (N' i)), ?_, hF.fromBlocks .zero .zero hG⟩
  intro i
  simp [fromBlocks_multiply, hM, hN]

lemma orth (p : ComparableDims w X Y) (h : ∀ i, M i * (M i)ᴴ = 1) : BoundedSurj w X Y M 0 := by
  have f : Fare w M 0 := .orth h
  exact ⟨p, f, _, h, f.conjTranspose⟩

end BoundedSurj

namespace BoundedInj

lemma of_conjTranspose (h : BoundedSurj w Y X (fun i => (M i)ᴴ) r) : BoundedInj w X Y M r := by
  simpa using h.conjTranspose

lemma inj (h : BoundedInj w X Y M r) (i) : Inj (M i) := by
  obtain ⟨N,hN,_⟩ := h.has_left
  have : Function.LeftInverse (N i).mulVec (M i).mulVec := fun x => by
    rw [mulVec_mulVec, hN, one_mulVec]
  exact this.injective

lemma mono (h : BoundedInj w X Y M r) (e : r ≤ s) : BoundedInj w X Y M s :=
  of_conjTranspose (h.conjTranspose.mono e)

lemma one : BoundedInj w X X (fun _ => 1) 0 :=
  ⟨.refl _, .one, (fun _ => 1), fun _ => Matrix.mul_one _, .one⟩

lemma trans (h : BoundedInj w X Y M r) {N} (k : BoundedInj w Y Z N s) :
    BoundedInj w X Z (fun i => N i * M i) (r+s) := by
  rw [add_comm]
  apply of_conjTranspose
  simpa using k.conjTranspose.trans h.conjTranspose

lemma kron (h : BoundedInj w X Y M r) {N} (k : BoundedInj w Z T N s) :
    BoundedInj w (X.prod Z) (Y.prod T) (fun i => M i ⊗ₖ N i) (r+s) := by
  apply of_conjTranspose
  simpa only [conjTranspose_kronecker] using h.conjTranspose.kron k.conjTranspose

lemma blocks (h : BoundedInj w X Y M r) {N} (k : BoundedInj w Z T N r) :
    BoundedInj w (X.sum Z) (Y.sum T) (fun i => fromBlocks (M i) 0 0 (N i)) r := by
  apply of_conjTranspose
  simpa [fromBlocks_conjTranspose] using h.conjTranspose.blocks k.conjTranspose

lemma orth (p : ComparableDims w X Y) (h : ∀ i, (M i)ᴴ * M i = 1) : BoundedInj w X Y M 0 :=
  of_conjTranspose (.orth p.symm fun i => by simpa using h i)

end BoundedInj

lemma BoundedSurj.nonneg (h : BoundedSurj w X Y M r) : 0 ≤ r := by
  obtain ⟨N,hN,hF⟩ := h.has_right
  have hr := h.fare.mul hF
  simp only [hN] at hr
  linarith [hr.one_nonneg]

lemma BoundedInj.nonneg (h : BoundedInj w X Y M r) : 0 ≤ r :=
  h.conjTranspose.nonneg

lemma BoundedSurj.kron_one (h : BoundedSurj w X Y M r) (Z : Reg ι) :
    BoundedSurj w (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ 1) r := by
  simpa only [add_zero] using h.kron (.one (X := Z))

lemma BoundedInj.kron_one (h : BoundedInj w X Y M r) (Z : Reg ι) :
    BoundedInj w (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ 1) r := by
  simpa only [add_zero] using h.kron (.one (X := Z))

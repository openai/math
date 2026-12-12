module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.CoeffDefs
import OAI.NumberTheory.Transcendence.Exponential.CM.Basis

/-!
# Embedding blocks in expanded coordinates

Projection, inclusion, cutting and joining blocks.
Uses the splitting basis of Exponential.CM.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Module Arith Arith.Local Deep Filter
variable {E : IntermediateField ℚ ℂ}
variable {d : Type} [DecidableEq d] [Fintype d]

variable (b : Basis d ℚ E)
variable {R S : Type} [CommRing R] [CommRing S]

section
omit [Fintype n] [DecidableEq d] [Fintype d]

lemma compat_rat [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (x : ℚ) :
    f (algebraMap ℚ R x) = algebraMap ℚ S x :=
  RingHom.ext_iff.mp (RingHom.ext_rat (f.comp (algebraMap ℚ R)) _) x

lemma map_sco [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (e : E) :
    (sco b n R e).map f = sco b n S e := by
  ext
  simp only [sco, Matrix.map_apply, of_apply]
  split
  · apply compat_rat
  · exact map_zero _

lemma map_pick (f : R →+* S) (l : E →+* R) :
    (pick b n l).map f = pick b n (f.comp l) := by
  ext
  simp [pick, apply_ite f]

end

omit [DecidableEq d] in
lemma pick_sco [Algebra ℚ R] (l : E →+* R) (e : E) :
    pick b n l * sco b n R e = l e • pick b n l := by
  ext i ⟨j,k⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, pick, sco,
    of_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : i = j
  · simp only [ite_eq_left h, ← compat_rat l, ← map_mul, ← map_sum,
      mul_comm (b _) (algebraMap _ _ _), ← Algebra.smul_def, b.sum_repr]
  · simp [h]

variable [NumberField E]

/-- Inclusion for an embedding. -/
def slot (n : Type) [DecidableEq n] (l : E →+* R) :
    Matrix (n × d) n R :=
  (pick b.traceDual n l).transpose

omit [Fintype n] in
lemma map_slot (f : R →+* S) (l : E →+* R) :
    (slot b n l).map f = slot b n (f.comp l) := by
  rw [slot, Matrix.transpose_map, map_pick]
  rfl

open scoped Classical in
lemma pick_slot_complex (l l' : E →+* ℂ) :
    pick b n l * slot b n l' = if l = l' then 1 else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, slot, pick, of_apply, transpose_apply,
    ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    rw [show ∑ x, l (b x) * l' (b.traceDual x) =
          (l ∘ b) ⬝ᵥ (l' ∘ b.traceDual) from rfl,
        dotProduct_comm, Exponential.dotProduct_embeddings_traceDual]
    split <;> simp
  · by_cases h' : l = l' <;> simp [h', h, Ne.symm h]

lemma sum_blocks :
    ∑ l : E →+* ℂ, slot b n l * pick b n l = 1 := by
  ext ⟨i,a⟩ ⟨j,c⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, slot, pick, of_apply, transpose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j
  · simp only [h, ite_true, ← map_mul, true_and]
    rw [Exponential.sum_embeddings, b.trace_traceDual_mul]
    by_cases h : a = c
    · simp [h]
    · simp [h, Ne.symm h]
  · simp [h]

lemma pick_slot (l : E →+* R) :
    pick b n l * slot b n l = 1 := by
  have h : pick b n (.id _) * slot b n (.id _) = 1 := by
    apply Matrix.map_injective (algebraMap E ℂ).injective
    beta_reduce
    rw [Matrix.map_mul, map_pick, map_slot, pick_slot_complex, ite_eq_left rfl,
      Matrix.map_one _ (map_zero _) (map_one _)]
  apply_fun (·.map l) at h
  rw [Matrix.map_mul, map_pick, map_slot, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

/-- Idempotent for the embedding expressed via coefficient scalars. -/
lemma slot_pick [Algebra ℚ R] (l : E →+* R) :
    slot b n l * pick b n l =
      ∑ i, l (b.traceDual i) • sco b n R (b i) := by
  ext ⟨i,a⟩ ⟨j,c⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, slot, pick, of_apply, transpose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, sco, smul_eq_mul]
  by_cases h : i = j
  · simp only [ite_eq_left h, ← compat_rat l, ← map_mul, ← map_sum]
    congr 1
    refine (b.traceDual.sum_repr _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [Algebra.smul_def, mul_comm]
    congr 2
    have hx := b.traceDual.traceDual_repr_apply (b x * b c) a
    rw [b.traceDual_traceDual] at hx
    rw [hx, b.traceDual_repr_apply]
    simp only [Algebra.traceForm_apply]
    congr 1
    ring
  · simp [h]

omit [DecidableEq m] [Fintype m] in
lemma picks_ext {A B : Matrix (n × d) m ℂ}
    (h : ∀ l, pick b n l * A = pick b n l * B) : A = B := by
  rw [← Matrix.one_mul A, ← Matrix.one_mul B, ← sum_blocks b,
    Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_assoc, h]

/-- Compression of a matrix. -/
def cut (l : E →+* R) (A : Matrix (n × d) (n × d) R) : Matrix n n R :=
  pick b n l * A * slot b n l

lemma map_cut (f : R →+* S) (l : E →+* R) (A : Matrix (n × d) (n × d) R) :
    (cut b l A).map f = cut b (f.comp l) (A.map f) := by
  rw [cut, Matrix.map_mul, Matrix.map_mul, map_pick, map_slot, cut]

lemma cut_one (l : E →+* R) : cut b l (1 : Matrix (n × d) (n × d) R) = 1 := by
  rw [cut, Matrix.mul_one, pick_slot]

lemma cut_eq {A : Matrix (n × d) (n × d) R} {l : E →+* R} {B}
    (h : pick b n l * A = B * pick b n l) :
    cut b l A = B := by
  rw [cut, h, Matrix.mul_assoc, pick_slot, Matrix.mul_one]

/-- Matrix respects coefficient scalars. -/
def Respects [Algebra ℚ R] (A : Matrix (n × d) (n × d) R) : Prop :=
  ∀ e, Commute (sco b n R e) A

namespace Respects

variable {b} [Algebra ℚ R] [Algebra ℚ S]
variable {A : Matrix (n × d) (n × d) R}

section
omit [NumberField E]

lemma map (h : Respects b A) (f : R →+* S) : Respects b (A.map f) := by
  intro e
  rw [← map_sco b f]
  exact (h e).map (f.mapMatrix (m:=n × d))

omit [DecidableEq d] in
lemma of_map (f : R →+* S) (hf : Injective f) (h : Respects b (A.map f)) :
    Respects b A := by
  intro e
  apply Matrix.map_injective hf
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, map_sco]
  exact h e

lemma inv {A : GL (n × d) R} (h : Respects b A.val) :
    Respects b (A⁻¹).val :=
  fun e => (h e).units_inv_right

end

lemma projector (h : Respects b A) (l : E →+* R) :
    Commute (slot b n l * pick b n l) A := by
  rw [slot_pick]
  exact Commute.sum_left _ _ _ fun _ _ => (h _).smul_left _

lemma pick_mul (h : Respects b A) (l : E →+* R) :
    pick b n l * A = cut b l A * pick b n l := by
  rw [cut, Matrix.mul_assoc, Matrix.mul_assoc, ← (h.projector l).eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, pick_slot, Matrix.one_mul]

lemma mul_slot (h : Respects b A) (l : E →+* R) :
    A * slot b n l = slot b n l * cut b l A := by
  rw [cut, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (h.projector l).eq,
    Matrix.mul_assoc, Matrix.mul_assoc, pick_slot, Matrix.mul_one]

lemma cut_mul (h : Respects b A) (l : E →+* R) (B) :
    cut b l (A * B) = cut b l A * cut b l B := by
  rw [cut, ← Matrix.mul_assoc, h.pick_mul, Matrix.mul_assoc (cut b l A),
    Matrix.mul_assoc (cut b l A)]
  rfl

lemma unit (h : Respects b A) (l : E →+* R) (hu : IsUnit A) :
    IsUnit (cut b l A) := by
  rcases hu with ⟨u,rfl⟩
  apply IsUnit.of_mul_eq_one (cut b l (u⁻¹).val)
  rw [← h.cut_mul, Units.mul_inv, cut_one]

end Respects

/-- Join blocks into a rational-dimension-size matrix. -/
def gatherBlocks (F : (E →+* ℂ) → Matrix n n ℂ) :=
  ∑ l, slot b n l * F l * pick b n l

lemma pick_gather (F : (E →+* ℂ) → Matrix n n ℂ) (l) :
    pick b n l * gatherBlocks b F = F l * pick b n l := by
  classical
  rw [gatherBlocks, Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc, pick_slot_complex]
  rw [Finset.sum_eq_single l]
  · simp
  · intro x _ h
    simp [Ne.symm h]
  · simp

lemma respects_gather (F : (E →+* ℂ) → Matrix n n ℂ) :
    Respects b (gatherBlocks b F) := by
  intro e
  apply picks_ext b
  intro l
  rw [← Matrix.mul_assoc, pick_sco, Matrix.smul_mul, pick_gather, ← Matrix.mul_assoc,
    pick_gather, Matrix.mul_assoc, pick_sco, Matrix.mul_smul]

/-- Join the blocks of a group representation. -/
def gatherHom {G : Type} [Group G] (f : (E →+* ℂ) → G →* GL n ℂ) :
    G →* GL (n × d) ℂ :=
  MonoidHom.toHomUnits {
    toFun := fun g => gatherBlocks b fun l => (f l g).val
    map_one' := by
      apply picks_ext b; intro l
      simp [pick_gather]
    map_mul' := by
      intro x y
      apply picks_ext b; intro l
      rw [pick_gather, ← Matrix.mul_assoc, pick_gather, Matrix.mul_assoc, pick_gather,
        map_mul, Units.val_mul, Matrix.mul_assoc] }

lemma pick_gatherHom {G : Type} [Group G] (f : (E →+* ℂ) → G →* GL n ℂ)
    (l) (g : G) :
    pick b n l * (gatherHom b f g).val = (f l g).val * pick b n l :=
  pick_gather b (fun j => (f j g).val) _

lemma respects_gatherHom {G : Type} [Group G] (f : (E →+* ℂ) → G →* GL n ℂ)
    (g : G) : Respects b (gatherHom b f g).val :=
  respects_gather b (fun j => (f j g).val)

end OAI.NumberTheory.Transcendence.MumfordTate.Companions

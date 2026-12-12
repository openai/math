module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Extension
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Approximation

/-!
# Arithmetic approximation of permutations

An arithmetic operator can approximate a prescribed permutation on the refined index and
displace a chosen state by at most a given tolerance. The approximations compose, and the
prescribed permutations transform by conjugation under a change of labels.

The estimates use the arithmetic action from `Schanuel.Pairing` and exponential
approximation from `Schanuel.PathCalibration`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open OAI.NumberTheory.Transcendence.Schanuel
open PathCalibration Presentation Leakage Circuit OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing
open Matrix Filter
open scoped Matrix.Norms.L2Operator Kronecker

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {X Y Z : Rack} {w : Waist p}

abbrev PermutationFamily (f : SelectedScales p) (X : Rack) :=
  ∀ i b, Equiv.Perm (X (f.n i) b)

/-- There is a driven arithmetic program with small displacement and tracing P. -/
def HasApproximatePermutation (w : Waist p) (x : Family f E X) (ε : ℝ) (P : PermutationFamily f X) : Prop :=
  ∃ d : Act f X X,
    Drives f w X d ∧ Close ε (x.run d) x ∧
    ∀ᶠ i in f.V, ∀ s θ,
      ExpClose (p.sky (f.n i)) (d i s θ).mat (fun b ↦ (P i b).pmat ℂ)

variable {x : Family f E X} {ε δ : ℝ} {P Q : PermutationFamily f X}

lemma family_seq (x : Family f E X) (d : Act f X Y) (e : Act f Y Z) :
    x.run (d.seq e) = (x.run d).run e :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ run_seq ..

lemma drives_perm (e : Pairing.Perm X X) : Drives f w X (e.act f) := by
  let g : Program X := fun n b ↦
    ⟨(e n b).pmat _, (e n b).symm.pmat _, Equiv.pmat_mul_symm _, Equiv.pmat_symm_mul _⟩
  refine ⟨g, ?_, Eventually.of_forall fun i s θ ↦ Eventually.of_forall fun b ↦ ?_⟩
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, .const 0, ?_⟩
    · simpa using Plan.Bounded.const (p := p) 0
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
        ⟨MatrixHeight.MeanPolyBound.permMatrix _, MatrixHeight.MeanPolyBound.permMatrix _⟩
  · exact (Equiv.pmat_map _ _).symm

namespace HasApproximatePermutation

lemma perm (e : Pairing.Perm X X) (hc : Close ε (x.perm e) x) :
    HasApproximatePermutation w x ε (fun i ↦ e (f.n i)) :=
  ⟨_, drives_perm e, hc, Eventually.of_forall fun _ _ _ ↦
    ExpClose.refl (bound_pmat _ _)⟩

lemma one : HasApproximatePermutation w x 0 (fun _ _ ↦ 1) :=
  perm (Pairing.Perm.refl X) (by rw [Family.perm_refl]; exact Close.zero _)

lemma weaken (h : HasApproximatePermutation w x ε P) (hle : ε ≤ δ) :
    HasApproximatePermutation w x δ P :=
  let ⟨_,hd,hc,ht⟩ := h; ⟨_, hd, hc.weaken hle, ht⟩

lemma congr (h : HasApproximatePermutation w x ε P) (eq : ∀ᶠ i in f.V, ∀ b, P i b = Q i b) :
    HasApproximatePermutation w x ε Q := by
  obtain ⟨d,hd,hc,ht⟩ := h
  refine ⟨d,hd,hc,?_⟩
  filter_upwards [eq, ht] with i eq ht
  rwa [funext eq] at ht

lemma mul (h : HasApproximatePermutation w x ε P) (k : HasApproximatePermutation w x δ Q) :
    HasApproximatePermutation w x (ε + δ) (fun i b ↦ P i b * Q i b) := by
  obtain ⟨d,⟨_,hd⟩,hc,ht⟩ := h
  obtain ⟨e,⟨_,kd⟩,kc,kt⟩ := k
  refine ⟨e.seq d, ⟨_,kd.seq hd⟩, ?_, ?_⟩
  · rw [add_comm, family_seq]
    exact (kc.run d).trans hc
  · filter_upwards [ht,kt] with i ht kt s θ
    simp only [Equiv.pmat_mul_perm]
    exact (ht s θ).mul (kt s θ)

/-- Add spectator at left. -/
lemma watch (h : HasApproximatePermutation w x ε P) (y : Family f E Y) :
    HasApproximatePermutation w (y.pack x) ε (fun i b ↦ (Equiv.refl _).prodCongr (P i b)) := by
  obtain ⟨d,⟨_,hd⟩,hc,ht⟩ := h
  refine ⟨(Act.id f Y).par d, ⟨_, Binds.id.par hd⟩, ?_, ?_⟩
  · rw [Family.run_pack, Family.run_id]
    exact hc.pack_left _
  filter_upwards [ht] with i ht s θ
  obtain ⟨r,hr,b⟩ := (ht s θ).error
  refine ExpClose.of_error hr (bound_pmat _ _) ?_
  simp only [Equiv.pmat_prodCongr, Equiv.pmat_refl]
  let one (b) : Matrix (Y (f.n i) b) (Y (f.n i) b) ℂ := 1
  have ho : Bound (p.sky (f.n i)) one 0 := bound_one _
  refine ((ho.kronecker b).mono (zero_add r).le).congr (Eventually.of_forall fun j ↦ ?_)
  ext ⟨_,_⟩ ⟨_,_⟩
  exact mul_sub ..

lemma reindex (h : HasApproximatePermutation w x ε P) (e : Pairing.Perm X Y) :
    HasApproximatePermutation w (x.perm e) ε
      (fun i b ↦ (e (f.n i) b).symm.trans ((P i b).trans (e (f.n i) b))) := by
  obtain ⟨d,⟨_,hd⟩,hc,ht⟩ := h
  refine ⟨_, ⟨_, hd.reindex e⟩, ?_, ?_⟩
  · rw [family_seq, family_seq, ← Family.perm, ← Family.perm, ← Family.perm_trans,
      show e.trans e.symm = Pairing.Perm.refl _ from funext fun _ ↦ funext fun _ ↦
        Equiv.self_trans_symm _, Family.perm_refl]
    exact hc.run _
  filter_upwards [ht] with i ht s θ
  obtain ⟨r,hr,b⟩ := (ht s θ).error
  refine ExpClose.of_error hr (bound_pmat _ _) ?_
  simp only [Pairing.Perm.symm, Equiv.pmat_trans,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (((bound_pmat _ _).mmul b).mmul (bound_pmat _ _)).mono (by rw [zero_add, add_zero])

/-- As `watch`, inserting after an idle component of the trace. -/
lemma insert {z : Family f E Z}
    (h : HasApproximatePermutation w (z.pack x) ε (fun i b ↦ (Equiv.refl _).prodCongr (P i b)))
    (y : Family f E Y) :
    HasApproximatePermutation w (z.pack (y.pack x)) ε (fun i b ↦
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (P i b))) := by
  have k := (h.watch y).reindex (((Pairing.Perm.assoc _ _ _).symm.trans
    ((Pairing.Perm.swap _ _).prod (.refl _))).trans (.assoc _ _ _))
  rw [Family.perm_trans, Family.perm_trans, Family.perm_assoc_symm, Family.perm_prod,
    Family.perm_swap, Family.perm_refl, Family.perm_assoc] at k
  exact k

end HasApproximatePermutation
end OAI.NumberTheory.Transcendence.Schanuel.Pairing

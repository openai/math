module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalPeriodPresentation
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

/-! # Change of coordinates and Tate twists of local period presentations -/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Function Matrix

variable {K : IntermediateField ℚ ℂ} {P Q : PrimitivePeriodFamilies K}
variable {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}

namespace LocalPeriodPresentation

lemma bind (h : LocalPeriodPresentation P x X)
    (k : ∀ {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}, P.accepts x X → LocalPeriodPresentation Q x X) :
    LocalPeriodPresentation Q x X := by
  induction h with
  | basic p => exact k p
  | tate => exact tate _
  | unit => exact unit _
  | sum _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
  | sub _ hh hi hl ih => exact ih.sub hh hi hl
  | quot _ hh hi hl ih => exact ih.quot hh hi hl
  | pull _ g hc he ih => exact ih.pull g hc he
  | branch _ hl ih => exact ih.branch hl
  | glue _ hc _ ih => exact .glue _ hc ih

open MatrixApprox in
lemma reindex (h : LocalPeriodPresentation P x X) (e : n ≃ m) :
    LocalPeriodPresentation P x (fun t => (X t).reindex e) := by
  refine h.quot (d := basisMap A e) (fun t => ⟨(X t).isHom_reindex e, ?_⟩)
    (mbij_basisMap e).surjective ⟨_, basisMap_mul_symm e⟩
  rw [RSys.dR_reindex]
  exact (basisMap_map A e (x t)).symm

-- Adapted from Pred.TensorClosed in RSys.Tate.
lemma lineTwist (h : LocalPeriodPresentation P x X) {Y : T → RSys ⊤ HT Unit}
    (k : LocalPeriodPresentation P x Y) :
    LocalPeriodPresentation P x (fun t => (X t).lineTwist (Y t)) := by
  simp_rw [RSys.lineTwist_eq_tens]
  exact (h.tens k).reindex _

lemma linePow {Y : T → RSys ⊤ HT Unit} (k : LocalPeriodPresentation P x Y) (a : ℤ) :
    LocalPeriodPresentation P x (fun t => (Y t).linePow a) := by
  induction a using Int.induction_on with
  | zero =>
    simp_rw [RSys.linePow_zero]
    exact unit _
  | succ _ ih =>
    simp_rw [RSys.linePow_add, RSys.linePow_one]
    exact ih.lineTwist k
  | pred _ ih =>
    simp_rw [sub_eq_add_neg, RSys.linePow_add, RSys.linePow_neg_one]
    exact ih.lineTwist k.dual

lemma tateTwist (h : LocalPeriodPresentation P x X) (a : ℤ) :
    LocalPeriodPresentation P x (fun t => (X t).tateTwist (archTate _) a) :=
  h.lineTwist ((tate x).linePow a)

/-- Pullback along a continuous map of marking spaces. -/
lemma restrict (h : LocalPeriodPresentation P x X) {S : Type} [TopologicalSpace S]
    {f : S → T} (hc : Continuous f) :
    LocalPeriodPresentation P (fun s => x (f s)) (fun s => X (f s)) :=
  h.pull (AlgHom.id K A) hc (fun _ => rfl)

lemma away (h : LocalPeriodPresentation P x X) (f : A) :
    LocalPeriodPresentation P (localizePoint x f) (fun t => X t) := by
  apply h.pull (IsScalarTower.toAlgHom K A _) continuous_subtype_val
  intro t
  ext a
  exact (localizePoint_algebraMap x f t a).symm

end LocalPeriodPresentation
end OAI.NumberTheory.Transcendence.IteratedPeriods

module

public import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval

/-!
# Conic coordinates act on any section
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG CategoryTheory Space QC
variable {k : Type} [CommRing k]
variable {A : CommAlgCat.{0} k} {ι : Type} {X : Space k} {L : Line X}

open scoped TensorProduct in
private lemma unique (x : X A) {a b : A}
    (h : ∀ y : L.sheaf.obj x, a • y = b • y) : a = b := by
  have same (t : L.dual.sheaf.obj x ⊗[A] L.sheaf.obj x) : a • t = b • t := by
    induction t using TensorProduct.inductionOn with
    | tmul => rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, h]
    | add t u ih jh => rw [smul_add, smul_add, ih, jh]
  obtain ⟨t, e⟩ := QC.Surjective.of_isIso L.eval x (1 : A)
  have e' : L.eval.app x (a • t) = L.eval.app x (b • t) := congrArg (L.eval.app x) (same t)
  rw [L.eval.app_smul, L.eval.app_smul, e] at e'
  exact (mul_one _).symm.trans (e'.trans (mul_one _))

lemma scalar_unique {t : ι → L.sheaf.Sec} (gen : Generates t)
    (y : X A) {a b : A} (h : ∀ i, a • (t i).eval y = b • (t i).eval y) : a = b := by
  refine unique (L := L) y ?_
  intro v
  have hv := (gen y).ge (Submodule.mem_top (x := v))
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hv hw => rw [smul_add, hv, hw, smul_add]
  | smul r _ _ hv => rw [smul_comm _ r, hv, smul_comm _ r]
  | mem _ hv =>
    obtain ⟨i, rfl⟩ := hv
    exact h i

theorem realize {t : ι → L.sheaf.Sec} (gen : Generates t)
    (c : ι → (unit X).Sec)
    (h : ∀ {A : CommAlgCat.{0} k} (x : X A) (i j),
      ((c i).eval x : A) • (t j).eval x = ((c j).eval x : A) • (t i).eval x)
    (s : L.sheaf.Sec) :
    ∃ z : (unit X).Sec, ∀ {A : CommAlgCat.{0} k} (x : X A) (i : ι),
      (z.eval x : A) • (t i).eval x = ((c i).eval x : A) • s.eval x := by
  have aux {A} (x : X A) (y : L.sheaf.obj x) :
      ∃ r : A, ∀ i, r • (t i).eval x = ((c i).eval x : A) • y := by
    have hy := (gen x).ge (Submodule.mem_top (x := y))
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact ⟨_, h x j⟩
    | add _ _ _ _ hy hz =>
      obtain ⟨r, hr⟩ := hy
      obtain ⟨s, hs⟩ := hz
      exact ⟨r + s, fun _ => by rw [add_smul, hr, hs, smul_add]⟩
    | smul r _ _ hy =>
      obtain ⟨s, hs⟩ := hy
      exact ⟨r * s, fun _ => by rw [mul_smul, hs, smul_comm]⟩
  choose z hz using fun {A} (x : X A) => aux x (s.eval x)
  refine ⟨⟨z, ?_⟩, hz⟩
  intro A B x y φ e
  change φ (z x) = z y
  refine scalar_unique gen y ?_
  intro i
  rw [hz]
  have m := congrArg (L.sheaf.map φ e) (hz x i)
  have k : φ ((c i).eval x : A) = ((c i).eval y : B) := (c i).naturality φ e
  rw [QC.map_smul', QC.map_smul', Sec.naturality, Sec.naturality, k] at m
  exact m

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

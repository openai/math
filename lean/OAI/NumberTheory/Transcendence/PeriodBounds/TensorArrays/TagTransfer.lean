module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Charge
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts

/-!
# Color transfer through tags

Literal transfer and its local-operator generalization;
ports witness using one term per variable pair.
Adapted from Schanuel.Presentation.ColumnCost, PadicSchanuel counterpart and OperatorBounds.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Matrix
open scoped Classical

variable {f : ValuationType} {a b d : PortLayout}
  {E : Matrix b.port a.port ℂ} {L R : ℝ}

namespace Fleck

lemma mono (h : Fleck f a b E L) (l : L ≤ R) : Fleck f a b E R := ⟨h.pure, h.onOp.mono l⟩

lemma transpose (h : Fleck f a b E L) : Fleck f b a Eᵀ L where
  pure := h.pure.pull (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)
  onOp := by
    cases f
    · exact Op.transpose h.onOp
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.transpose h.onOp

lemma probe {e : a.port → b.port} (he : Function.Injective e) (hl : a.net.Local b.net e) :
    Fleck f b a (probe e) 1 := by
  refine ⟨probe_pure hl, ?_⟩
  cases f
  · exact probe_op he
  · exact probe_opₚ _

lemma one [DecidableEq a.port] : Fleck f a a 1 1 := by
  have eq : OAI.NumberTheory.Transcendence.Schanuel.Presentation.probe (@id a.port) = 1 := by
    ext; rw [probe_apply, one_apply]; rfl
  rw [← eq]
  exact probe Function.injective_id a.net.local_id

open scoped Matrix.Norms.L2Operator in
lemma smul (h : Fleck f a b E L) (c : ℂ) : Fleck f a b (c • E) (f.v c * L) where
  pure := (Layout.pure_const _ c).mul h.pure
  onOp := by
    cases f
    · rw [ValuationType.on_arch, norm_smul]
      exact mul_le_mul_of_nonneg_left (ValuationType.on_arch.mp h.onOp) (norm_nonneg _)
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.smul h.onOp c

open scoped Matrix.Norms.L2Operator in
lemma zero : Fleck f a b 0 0 where
  pure := Layout.pure_const _ (0 : ℂ)
  onOp := by
    cases f
    · simp [ValuationType.on_arch]
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.zero

lemma mul {F : Matrix a.port d.port ℂ} (h : Fleck f a b E L)
    (g : Fleck f d a F R) : Fleck f d b (E * F) (L * R) where
  pure := by
    let n := (b.net.prod d.net).prod a.net
    have he : n.Local (b.net.prod a.net) (fun p => (p.1.1,p.2)) :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    have hf : n.Local (a.net.prod d.net) (fun p => (p.2,p.1.2)) :=
      fun _ _ _ h => ⟨h.2,h.1.2⟩
    exact ((h.pure.pull he).mul (g.pure.pull hf)).contract
  onOp := h.onOp.mul g.onOp

end Fleck

namespace Speckle

variable {m n : ℕ}

lemma mono (h : Speckle f a b E m L) (hl : L ≤ R) : Speckle f a b E m R :=
  h.imp fun _ he => ⟨fun i => (he.1 i).mono hl, he.2⟩

lemma sum {I : Type} [Fintype I] {S : I → Matrix b.port a.port ℂ}
    (h : ∀ i, Fleck f a b (S i) L) : Speckle f a b (∑ i, S i) (Fintype.card I) L :=
  ⟨_, fun _ => h _, (Fintype.equivFin I).symm.sum_comp S⟩

lemma single (h : Fleck f a b E L) : Speckle f a b E 1 L :=
  ⟨fun _ => E, fun _ => h, by simp⟩

lemma transpose (h : Speckle f a b E m L) : Speckle f b a Eᵀ m L := by
  obtain ⟨s, h, rfl⟩ := h
  exact ⟨_, fun i => (h i).transpose, (transpose_sum ..).symm⟩

lemma mul {F : Matrix a.port d.port ℂ} (h : Speckle f a b E m L)
    (g : Speckle f d a F n R) : Speckle f d b (E * F) (m*n) (L*R) := by
  obtain ⟨s, h, rfl⟩ := h
  obtain ⟨t, g, rfl⟩ := g
  rw [Matrix.sum_mul]
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Matrix.mul_sum] using sum (S := fun ij : Fin m × Fin n =>
    s ij.1 * t ij.2) (fun _ => (h _).mul (g _))

end Speckle

variable {A B : Type}

lemma Tint.coat {g : Gen A} {h : Gen B} {W} (w : Tint f L g h W) [Fintype A]
    (hl : 0 ≤ L) : Coat f L g h W := by
  cases w with
  | zero => exact ⟨0, Fleck.zero.mono hl, by simp⟩
  | copy _ c hc => exact ⟨c • 1, (Fleck.one.smul c).mono (by simpa), by simp⟩

lemma Clay.Tinted.coated {u v : Clay} {W} (h : u.Tinted v W f L)
    (hl : 0 ≤ L) : u.Coated v W f L :=
  fun i j => (h i j).coat hl

lemma Tablet.Literal.colored [Fintype A] {p : Tablet A} {q : Tablet B} {M}
    (h : p.Literal q M f L) (hl : 0 ≤ L) : p.Colored q M f L :=
  h.imp fun _ w => ⟨w.1.coated hl, w.2⟩

namespace Stamp

variable {m : A → PortLayout} {n : B → PortLayout} (s : Stamp m) (t : Stamp n)

lemma fleck (i : A) : Fleck f s.portLayout (m i) (probe (s.ink i)) 1 :=
  Fleck.probe (s.injective i) (s.loc i)

lemma scatter_eval [Fintype A] (x : ∀ i, (m i).port → ℂ) (i : A) :
    (∑ j, (probe (s.ink j))ᵀ *ᵥ x j) ∘ s.ink i = x i := by
  ext p
  rw [Function.comp_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [probe_transpose_mulVec (s.injective i), (s.injective i).extend_apply]
  · intro j _ hj
    rw [probe_transpose_mulVec (s.injective j)]
    exact Function.extend_apply' _ _ _ (by rintro ⟨q, e⟩; exact hj (s.sector e))
  · simp

end Stamp

lemma Clay.Coated.realize {u v : Clay} {W} (h : u.Coated v W f L)
    (s : u.Ink) (t : v.Ink) :
    ∃ E, Speckle f s.portLayout t.portLayout E (v.number * u.number) L ∧
      (show Matrix (Sigma v.V) t.portLayout.port ℂ from (t.stack v.g).mat) * E =
        W * (show Matrix (Sigma u.V) s.portLayout.port ℂ from (s.stack u.g).mat) := by
  choose N hN eq using h
  let T (j : v.I) (i : u.I) := N i j * probe (s.ink i)
  refine ⟨∑ j, (probe (t.ink j))ᵀ * (∑ i, T j i), ?_, ?_⟩
  · have h (z : v.I × u.I) :
        Fleck f s.portLayout t.portLayout ((probe (t.ink z.1))ᵀ * T z.1 z.2) L := by
      simpa [T] using (t.fleck z.1).transpose.mul ((hN z.2 z.1).mul (s.fleck z.2))
    simpa only [Clay.number, Fintype.card_prod, Fintype.sum_prod_type, Matrix.mul_sum] using Speckle.sum h
  apply Matrix.ext_of_mulVec_single
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  ext ⟨j, y⟩
  simp_rw [sum_mulVec, ← mulVec_mulVec]
  rw [t.stack_eval, t.scatter_eval, sum_mulVec, mulVec_sum, Finset.sum_apply]
  conv_rhs => rw [mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold T
  rw [← mulVec_mulVec, probe_mulVec, mulVec_mulVec, eq, ← mulVec_mulVec]
  simp_rw [s.stack_eval]
  rfl

lemma Tablet.Colored.realize [Fintype A] {p : Tablet A} {q : Tablet B} {M}
    (h : p.Colored q M f L) (s : p.clay.Ink) (t : q.clay.Ink) :
    ∃ E, Speckle f s.portLayout t.portLayout E (q.clay.number * p.clay.number) L ∧
      (p.pack s).Action (q.pack t) M E := by
  obtain ⟨W, h, pass⟩ := h
  obtain ⟨E, he, e⟩ := h.realize s t
  refine ⟨E, he, fun ⦃v x⦄ hv => ?_⟩
  rw [pack_sol, mulVec_mulVec, e, ← mulVec_mulVec]
  exact pass ((p.pack_sol ..).mp hv)

lemma Clay.tinted_scalar (u : Clay) [DecidableEq u.Var] {c : ℂ} (hc : f.v c ≤ L) :
    u.Tinted u (c • 1) f L := by
  intro i j
  by_cases e : i = j
  · subst j
    convert Tint.copy (u.g i) c hc using 1
    ext
    simp [one_apply]
  · convert Tint.zero (f := f) (L := L) (u.g i) (u.g j) using 1
    ext; simp [one_apply, Ne.symm e]

lemma Clay.tinted_one (u : Clay) [DecidableEq u.Var] (hl : 1 ≤ L) :
    u.Tinted u 1 f L := by
  simpa using u.tinted_scalar (f := f) (c := 1) (by simpa)

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

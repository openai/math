module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Mass

/-!
# Normalized realization
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

variable (vary : ∀ r, 0 < r → ∃ E : N, len N E = r)
include vary

namespace Arc

lemma pad (D : Arc M N) {w : ℝ} (hw : 0 < w) :
    ∃ d, ∃ i : (Panel D.P .one).Emb d, D.At i 0 ∧ D.S.total d = w := by
  let m := Panel D.P .leaf
  have g : D.Green m := D.green_panel .leaf
  have h1 : 0 < D.S.total m := D.jewel.positive g
  let r : M.Sq Unit := (3/4 : ℝ) • M.eye _
  have hr : M.PD r := M.pd_eye.smul (by norm_num)
  have h2 := hr.det_pos
  have h3 := div_pos hw (mul_pos h1 h2)
  obtain ⟨E, hE⟩ := vary _ h3
  let c : Bonus N := ⟨E, hE.symm ▸ h3⟩
  let k := Function.Embedding.refl Shape.leaf.pos
  let t := D.tabs (A := .leaf) (B := .leaf) k (fun _ => c)
  have sc : D.L.AllSpread t := fun _ => (D.staple_props c).1
  have eq : M.resp (D.L.cov m) (D.L.queries t) = r := by
    have q : D.L.queries t = M.pins k :=
      Matrix.ext fun i j => congrArg (fun z => z i ()) (D.query_tab c (k j))
    rw [q, Meter.cov]
    erw [D.L.queries_one, M.fullCov_zero]
    exact M.resp_eye_pins k.injective
  have hp : M.PD (M.resp (D.L.cov m) (D.L.queries t)) := eq.symm ▸ hr
  let a : D.Stack (Panel D.P .one) (fun _ => false) (fun _ => c) :=
    .panel _ _ (fun _ => rfl)
  let s : D.Stack (m.take t) (fun _ => true) (fun _ => c) :=
    (Stack.panel (fun _ => false) (fun _ => c) (fun _ => rfl)).take k (fun _ => rfl) _
      (fun j => ⟨fun _ => Or.inr ⟨j,rfl⟩, fun _ => rfl⟩)
  obtain ⟨i,_⟩ := a.emb s (.ofIsEmpty) (fun j => Empty.elim j) (fun _ => rfl)
  refine ⟨_, i, ⟨(D.green_take t).mpr ⟨g, sc, hp⟩, a.free s i (fun j => Empty.elim j),
    Matrix.ext fun j => Empty.elim j⟩, ?_⟩
  have bonus : D.L.bonuses t = len N E :=
    (D.L.bonuses_leaf _).trans (D.staple_props c).2.2.1
  rw [D.jewel.fare _ g, D.jewel.fare_spread sc hp, eq, bonus, hE]
  field_simp

variable [SurfaceTheorem]

lemma Legal.exists_unit {X} (h : D.Legal m X) :
    ∃ n, ∃ i : m.Emb n, D.At i X ∧ D.S.total n = 1 := by
  obtain ⟨s, i, hi⟩ := h.exists_at
  have h1 := D.jewel.positive hi.green
  obtain ⟨d,j,hj,h2⟩ := D.pad vary (inv_pos.mpr h1)
  let a := Machine.Emb.left m (Panel D.P .one)
  have hf := D.free_of_surj a (by rintro (k|k); exact ⟨k,rfl⟩; exact Empty.elim k)
  have hz : (M.attach X 0 0).submatrix a.a a.a = X := M.attach_inl_inl ..
  refine ⟨_, a.trans (i.pair j), hz ▸ (hi.pair hj).restrict hf, ?_⟩
  rw [D.S.total_pair D.scene, h2, mul_inv_cancel₀ h1.ne']

end Arc

variable {g : Gallery D}

/-- Evaluate on this book. -/
@[instance_reducible]
def Book.fresh [SurfaceTheorem] [Fintype ι] (b : Book g ι m) : Session g ι where
  stage := m
  b := b
  scene := (b.legal.exists_unit vary).choose
  run := (b.legal.exists_unit vary).choose_spec.choose
  here := (b.legal.exists_unit vary).choose_spec.choose_spec.left
  total := (b.legal.exists_unit vary).choose_spec.choose_spec.right

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

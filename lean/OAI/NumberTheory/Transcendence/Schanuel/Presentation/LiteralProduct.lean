module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorSolution
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws
public import OAI.Analysis.PermutationMatrix
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator

/-!
# Tensor product on literal presentations
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice

lemma Inj.kron {X Y Z A : Type} [Fintype X] [Fintype Z]
    {M : Matrix Y X ℂ} {N : Matrix A Z ℂ} (h : Inj M) (k : Inj N) :
    Inj (M ⊗ₖ N) := by
  intro v w h'
  have h₁ (a : A) := h (a₁ := fun x => (N *ᵥ (fun z => v (x,z))) a)
      (a₂ := fun x => (N *ᵥ (fun z => w (x,z))) a)
      (funext fun y => (kron_mulVec ..).symm.trans ((congrFun h' (y,a)).trans (kron_mulVec ..)))
  ext ⟨x,z⟩
  exact congrFun (k (funext fun a => congrFun (h₁ a) x)) z

namespace Cost

variable {m n k l : PortLayout} {t : ℝ}

lemma kron {E : Matrix n.port m.port ℂ} {F : Matrix l.port k.port ℂ}
    {a b : ℝ} (h : Cost t m n E a) (g : Cost t k l F b) :
    Cost t (m.prod k) (n.prod l) (E ⊗ₖ F) (a+b) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, ?_, ?_⟩
  · refine (h.tp.tmul g.tp).pull
      (f := fun z : (n.port × l.port) × m.port × k.port =>
         ((z.1.1,z.2.1),(z.1.2,z.2.2))) ?_
    intro s x y i
    exact ⟨⟨fun _ e => (i.1 _ e).1, fun _ e => (i.2 _ e).1⟩,
      fun _ e => (i.1 _ e).2, fun _ e => (i.2 _ e).2⟩
  · rw [add_div, Real.exp_add]
    exact h.op.kronecker g.op

lemma perm [DecidableEq m.port] (e : m.port ≃ n.port)
    (h : m.net.Local n.net e) : Cost t m n (e.pmat ℂ) 0 := by
  rw [show e.pmat ℂ = policy ℂ e.symm by ext; simp [Equiv.pmat_apply, policy]]
  refine ⟨le_rfl, (policy_pure (h.symm.map wall)).tp, ?_⟩
  rw [zero_div, Real.exp_zero]
  exact Op.policy e.symm.injective

end Cost

namespace Rep

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι}

/-- An inexpensive change of layout mapping solutions. -/
lemma lit_of_solution {p : Rep W d X} {q : Rep W d Y} {M : Mats Y X}
    (σ : ∀ i, (p.pp i).portLayout.port ≃ (q.pp i).portLayout.port)
    (hl : ∀ i, (p.pp i).portLayout.net.Local (q.pp i).portLayout.net (σ i))
    (hs : ∀ i v x, (p.pp i).Sol v x →
      (q.pp i).Sol (v ∘ (σ i).symm) (M i *ᵥ x)) :
    p.Lit q M := by
  refine lit_of_cost_zero (fun i => ⟨_, Cost.perm (σ i) (hl i), ?_⟩)
  intro v x h
  rw [Equiv.pmat_mulVec]
  exact hs i v x h

/-- Lifting a literal arrow through the tensor product. -/
lemma Lit.prod_left [Kit] {p : Rep W d X} {r : Rep W d Z} {M : Mats Z X}
    (h : p.Lit r M) (q : Rep W e Y) :
    (p.prod q).Lit (r.prod q) (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,h.mono ?_⟩
  rintro i ⟨E,hE,hs⟩
  exact ⟨_, add_zero (a i) ▸ hE.kron (Kit.identity (q.pp i).portLayout),
    hs.prod_left (q.pp i)⟩

lemma lit_swap (p : Rep W d X) (q : Rep W e Y) (g : W.Fits (d*e) f) (k : W.Fits (e*d) f) :
    ((p.prod q).rescale g).Lit ((q.prod p).rescale k)
      (fun i => (Equiv.prodComm (X i) (Y i)).pmat ℂ) := by
  refine lit_of_solution (fun _ => Equiv.prodComm ..) (fun _ _ _ _ h => ⟨h.2,h.1⟩) ?_
  intro i v x hs
  rw [Equiv.pmat_mulVec]
  exact (PP.sol_prod_swap (p.pp i) (q.pp i) v x).mp hs

lemma Lit.prod_right [Kit] {p : Rep W d X} {r : Rep W d Z} {M : Mats Z X}
    (h : p.Lit r M) (q : Rep W e Y) :
    (q.prod p).Lit (q.prod r) (fun i => (1 : Matrix (Y i) _ ℂ) ⊗ₖ M i) := by
  have g := W.fits_refl (e*d)
  have k : W.Fits (d*e) (e*d) := Pace.fits_of_eq (by ext; simp [mul_comm])
  have h' := (lit_swap r q k g).comp (((h.prod_left q).rescale k).comp (lit_swap q p g k))
  apply Lit.congr h'
  apply Eventually.of_forall
  intro i
  rw [Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨y,z⟩ ⟨y',x⟩
  exact mul_comm (M i z x) ((1 : Matrix (Y i) _ ℂ) y y')

lemma Lit.prod [Kit] {p : Rep W d X} {r : Rep W d Z} {M : Mats Z X}
    {q : Rep W e Y} {s : Rep W e T} {N : Mats T Y}
    (h : p.Lit r M) (k : q.Lit s N) :
    (p.prod q).Lit (r.prod s) (fun i => M i ⊗ₖ N i) := by
  simpa only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] using
    (k.prod_right r).comp (h.prod_left q)

lemma lit_pull_prod {p : Rep W d Z} {q : Rep W e Y}
    {M : Mats Z X} {h : ∀ i, Inj (M i)} {r : Rep W (d*e) T}
    {N : Mats (X.prod Y) T} :
    r.Lit ((p.pull X M h).prod q) N ↔
    r.Lit (p.prod q) (fun i => (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) * N i) := by
  simp only [Lit, prod_pp, pull_pp, PP.Action, PP.sol_prod, PP.sol_pull,
    ← mulVec_mulVec, PP.toCol_kron]
  rfl

variable [Kit]

lemma lit_guard_prod {p : Rep W d X} {s : Rep W d Z} {q : Rep W e Y}
    {M : Mats Z X} {r : Rep W (d*e) T} {N : Mats (X.prod Y) T} :
    r.Lit ((p.guardAlong s M).prod q) N ↔
    r.Lit (p.prod q) N ∧
      r.Lit (s.prod q) (fun i => (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) * N i) := by
  constructor
  · intro h
    refine ⟨?_, ((guardAlong_lit_right p s M).prod_left q).comp h⟩
    simpa using ((guardAlong_lit_left p s M).prod_left q).comp h
  rintro ⟨h,k⟩
  rw [guardAlong, lit_pull_prod]
  have a := ((lit_rows.mpr ⟨lit_one p, lit_zero p s⟩).prod_left q).comp h
  have b := ((lit_rows.mpr ⟨lit_zero s p, lit_one s⟩).prod_left q).comp k

  apply (a.add b).congr
  refine .of_forall fun i => ?_
  rw [Pi.add_apply, ← Matrix.mul_assoc, ← Matrix.add_mul, ← mul_kronecker_mul,
    Matrix.mul_one, ← add_kronecker]
  simp [fromRows_mul]
  congr 2
  ext (x|x) <;> simp

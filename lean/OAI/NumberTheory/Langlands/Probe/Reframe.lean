module

public import OAI.NumberTheory.Langlands.Probe.Stamp
public import OAI.NumberTheory.Langlands.Probe.Relabel
public import OAI.NumberTheory.Langlands.Probe.Zoom
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Change of frame: relabel axes or zoom widths
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Filter Euler

variable {ι κ : Type} {d : ι → ℕ} {e : κ → ℕ}

namespace Stamp

open Polynomial

private lemma change_poly [Finite ι]
    (r : Relabel d e) (φ : (ι → ℂ) → κ → ℂ)
    (aff : ∀ k, ∃ a b : ℂ, ∀ x, φ x k = a * x (r.e k) + b)
    {p : MvPolynomial κ ℂ} (hp : p ∈ subbox ℂ e) :
    ∃ q ∈ subbox ℂ d, ∀ x, q.eval x = p.eval (φ x) := by
  classical
  have sep : Separate d (fun _ => id) (fun x => p.eval (φ x)) := by
    intro i x
    obtain ⟨k,rfl⟩ := r.e.surjective i
    obtain ⟨a,b,ab⟩ := aff k
    obtain ⟨s,sd,ev⟩ := separate_eval (fun _ => id) hp k (φ x)
    refine ⟨s.comp (C a * X + C b), ?_, fun t => ?_⟩
    · rw [r.dim]
      refine natDegree_comp_le.trans ?_
      have : (C a * X + C b).natDegree ≤ 1 := (natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by simp)) (by simp))
      simpa using Nat.mul_le_mul sd this
    · change p.eval _ = Polynomial.eval t _
      rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
      specialize ev (a*t+b)
      change p.eval (Function.update (φ x) k _) = s.eval _ at ev
      refine Eq.trans ?_ ev
      apply congrArg (MvPolynomial.eval · p)
      funext j
      obtain rfl | ne := eq_or_ne j k
      · rw [Function.update_self, ab, Function.update_self]
      · obtain ⟨_,_,e⟩ := aff j
        rw [Function.update_of_ne ne, e, e x, Function.update_of_ne (r.e.injective.ne ne)]
  exact ⟨_, interp_mem .., sep.eval_interp (fun _ i => (i : ℕ)) (fun _ => finCast_injective _)⟩

lemma change [Finite ι] {G H : Type} {emb : G → ℂ} {emb' : H → ℂ}
    {f : (κ → H) → ℂ} {T g} (h : Stamp e emb' f T g)
    (r : Relabel d e) (φ : (ι → ℂ) → κ → ℂ)
    (aff : ∀ k, ∃ a b : ℂ, ∀ x, φ x k = a * x (r.e k) + b)
    {level : (ι → G) → κ → H} {param : (ι → ℂ) → κ → ℂ}
    (lv : ∀ x, φ (emb ∘ x) = emb' ∘ level x)
    (pm : ∀ z, φ (-z) = -param z)
    {S} (dom : Set.MapsTo param S T) :
    Stamp d emb (fun x => f (level x)) S (fun z => g (param z)) := by
  obtain ⟨p,pd,a,b⟩ := h
  obtain ⟨q,qd,qe⟩ := change_poly r φ aff (mem_subbox.mpr pd)
  exact ⟨q,mem_subbox.mp qd,fun x => by rw [qe, lv, ← a],
    fun z hz => by rw [qe, pm, ← b _ (dom hz)]⟩

end Stamp

variable [Fintype ι] [Fintype κ]
  {C A : TriCat.{0}} {Δ : (κ → ℚ) → C ⥤ A}
  {P : Price A} {W : (κ → ℂ) → Price C}

/-- Conditions transporting a model to new coordinates. -/
structure Reframe (d : ι → ℕ) (e : κ → ℕ)
    (level : (ι → ℚ) → κ → ℚ) (param : (ι → ℂ) → κ → ℂ) : Prop where
  inverse : ∃ g, Function.LeftInverse g level ∧ Function.RightInverse g level ∧ Continuous g
  continuous : Continuous param
  mem : Set.MapsTo param upper upper
  right (z x) : Probe.right d z (real x) = Probe.right e (param z) (real (level x))
  left (z x) : Probe.left d z (real x) = Probe.left e (param z) (real (level x))
  stamp {f g} : Stamp e ((↑) : ℚ → ℂ) f upper g →
    Stamp d ((↑) : ℚ → ℂ) (f ∘ level) upper (g ∘ param)

variable {lv : (ι → ℚ) → κ → ℚ} {pm : (ι → ℂ) → κ → ℂ}

lemma Reframe.eventually (r : Reframe d e lv pm) (y)
    (u : (κ → ℚ) → Prop) (h : ∀ᶠ x in nhds y, u (lv x)) :
    ∀ᶠ x in nhds (lv y), u x := by
  obtain ⟨g,a,b,c⟩ := r.inverse
  rw [← a y] at h
  exact ((c.tendsto _).eventually h).mono fun x v => b x ▸ v

lemma View.reframe (t : View e Δ P W) (r : Reframe d e lv pm) :
    View d (Δ ∘ lv) P (W ∘ pm) where
  exact _ := t.exact _
  complete _ := t.complete _
  continuousOn := t.continuousOn.comp r.continuous.continuousOn r.mem
  charge X := r.stamp (f := fun x => P.Z ((Δ x).obj X)) (g := fun z => (W z).Z X) (t.charge X)
  eval_ge hz x := by rw [r.right]; exact t.eval_ge (r.mem hz) _
  eval_low hz x := by rw [r.left]; exact t.eval_low (r.mem hz) _
  eval_mass hz x := t.eval_mass (r.mem hz) _

lemma Model.reframe (t : Model e Δ P W) (r : Reframe d e lv pm) :
    Model d (Δ ∘ lv) P (W ∘ pm) where
  toView := t.toView.reframe r
  recover_ge hz y h := by
    rw [r.left]
    exact t.recover_ge (r.mem hz) _ (r.eventually _ _ h)
  recover_low hz y h := by
    rw [r.right]
    exact t.recover_low (r.mem hz) _ (r.eventually _ _ h)
  recover_mass hz := by
    classical
    obtain ⟨g,_,b,_⟩ := r.inverse
    obtain ⟨s,K,k,u⟩ := t.recover_mass (r.mem hz)
    refine ⟨s.image g,K,k,fun X ε he h => u X ε he fun x hx => ?_⟩
    rw [← b x]
    exact h _ (Finset.mem_image_of_mem _ hx)

lemma Priced.reframe (t : Priced e Δ) (r : Reframe d e lv pm) :
    Priced d (Δ ∘ lv) :=
  fun p => ⟨_,(t.model p).reframe r⟩

namespace Relabel

lemma reframe (r : Relabel d e) :
    Reframe d e r.level r.level where
  inverse := by
    refine ⟨r.symm.level,?_,?_,?_⟩
    · intro x; ext; simp [symm]
    · intro x; ext; simp [symm]
    · exact continuous_pi (fun _ => continuous_apply _)
  continuous := continuous_pi (fun _ => continuous_apply _)
  mem _ h i := h _
  right z x := by
    rw [right, right, ← r.e.sum_comp]
    simp only [r.dim]
    rfl
  left z x := by
    rw [left, left, ← r.e.sum_comp]
    simp only [r.dim]
    rfl
  stamp h := h.change r r.level
    (fun _ => ⟨1,0,fun _ => by simp⟩) (fun _ => rfl) (fun _ => rfl)
    (fun _ h _ => h _)

end Relabel

namespace Zoom

omit [Fintype ι] in
lemma symm_param_apply (u : Zoom ι) (z i) :
    u.symm.param z i = u.step i * z i - u.origin i := by
  have h := u.step_ne_zero i
  simp [param_apply, symm]
  field_simp
  ring

lemma reframe (u : Zoom ι) (d : ι → ℕ) :
    Reframe d d u.level u.symm.param where
  inverse := ⟨_,u.symm_level,u.level_symm,u.symm.continuous_level⟩
  continuous := u.symm.continuous_param
  mem _ h := u.symm.param_mem h
  right z x := by rw [param_right, symm_level]
  left z x := by rw [param_left, symm_level]
  stamp h := by
    refine h.change (Relabel.refl d) (fun x i => u.step i * x i + u.origin i)
      (fun i => ⟨u.step i, u.origin i, fun _ => rfl⟩) ?_ ?_ (fun _ h => u.symm.param_mem h)
    · intro x
      funext
      simp [level_apply]
    · intro z
      funext
      rw [Pi.neg_apply, Pi.neg_apply, symm_param_apply]
      ring

end Zoom

end OAI.NumberTheory.Langlands.Probe

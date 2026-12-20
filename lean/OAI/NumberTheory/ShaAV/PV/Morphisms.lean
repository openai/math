module
public import OAI.NumberTheory.ShaAV.PV.Regular

/-! # Projective morphisms -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open Filter

/-- Induction on a form by adding and multiplying. -/
theorem form_induction (X : PV) {P : ℕ → (X → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var : ∀ i, P 1 (X.var i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero, Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    exact const c
  | succ d ih =>
    rw [← X.forms_mul d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [X.forms_one] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact var i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-- The degree-d forms presenting φ run as a tuple with common scalar factor g. -/
def Presents (X Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : Prop :=
  ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d


variable {X Y Z : PV} {φ : X → Y} {ψ : Y → Z}

theorem Presents.pull {d : ℕ} {g : X → ℂ} (h : X.Presents Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine Y.form_induction (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d*n))
    ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact X.const_mem c
  · intro i; rw [pow_one, mul_one]; exact h i
  · intro n
    change g ^ n * 0 ∈ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro n f f' h1 h2
    change g ^ n * ((f ∘ φ) + (f' ∘ φ)) ∈ _
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro n m f f' h1 h2
    change g ^ (n+m) * ((f ∘ φ) * (f' ∘ φ)) ∈ _
    rw [pow_add, mul_mul_mul_comm, Nat.mul_add]
    exact X.mul_mem h1 h2

theorem Reg.presents (h : X.Reg Y φ) (x : X) :
    ∃ d g, g x ≠ 0 ∧ X.Presents Y φ d g := h x

theorem Reg.id (X : PV) : X.Reg X id := by
  intro x
  refine ⟨1,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.var_mem _


theorem Reg.const (X Y : PV) (y : Y) : X.Reg Y (fun _ => y) := by
  intro x
  refine ⟨0,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.const_mem _

theorem Reg.comp (k : Y.Reg Z ψ) (h : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  obtain ⟨e,t,hy,ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact hg.pull (ht i)

theorem Reg.tendsto (h : X.Reg Y φ) (x : X) : Tendsto φ (X.nhds x) (Y.nhds (φ x)) := by
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  refine tendsto_def.mpr (fun s hs => X.mem_nhds.mpr ?_)
  obtain ⟨n,f,hf,hfx,hsub⟩ := Y.mem_nhds.mp hs
  exact ⟨_,_,hg.pull hf,mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

attribute [local instance] top
theorem Reg.continuous (h : X.Reg Y φ) : @Continuous X Y X.top Y.top φ :=
  continuous_iff_continuousAt.mpr h.tendsto


theorem RegAt.comp {x : X} {f : Y → ℂ} (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) :
    X.RegAt x (f ∘ φ) := by
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  obtain ⟨n,b,hb,hbx,hbf⟩ := k
  refine ⟨_,_, hg.pull hb,mul_ne_zero (pow_ne_zero _ hx) hbx,?_⟩
  rw [mul_assoc]
  exact hg.pull hbf

theorem Reg.isClosed_eq {φ' : X → Y} (h : X.Reg Y φ) (k : X.Reg Y φ') :
    X.IsClosed {x | φ x = φ' x} := by
  rw [X.isClosed_iff]
  intro x van
  change φ x = φ' x
  obtain ⟨d,g,hx,hg⟩ := h x
  obtain ⟨e,t,kx,ht⟩ := k x
  refine Y.ext fun i j => ?_
  apply mul_left_cancel₀ (mul_ne_zero hx kx)
  have hvan := van _ _ ((X.forms (d+e)).sub_mem
    (X.mul_mem (hg i) (ht j)) (X.mul_mem (hg j) (ht i))) (by
      intro z hz
      change φ z = φ' z at hz
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hz]
      exact sub_eq_zero.mpr (by ac_rfl))

  rw [mul_mul_mul_comm (g x) (t x), mul_mul_mul_comm (g x) (t x)]
  exact sub_eq_zero.mp hvan

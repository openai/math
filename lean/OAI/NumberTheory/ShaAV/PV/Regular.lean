module
public import OAI.NumberTheory.ShaAV.PV.Forms

/-! # Topology and regular functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open Filter TopologicalSpace

attribute [local instance] top

variable (X : PV) {d e : ℕ} {f g : X → ℂ} {x : X}

theorem basic_opens :
    IsTopologicalBasis {s : Set X | ∃ d f, f ∈ X.forms d ∧ s = Function.support f} := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨0,1,X.one_mem,Set.ext (by simp)⟩
  · rintro - ⟨d,f,hf,rfl⟩ - ⟨e,g,hg,rfl⟩
    exact ⟨_,_,X.mul_mem hf hg,Set.ext (by simp)⟩

theorem mem_nhds {s : Set X} :
    s ∈ X.nhds x ↔ ∃ d f, f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  constructor
  · intro h
    obtain ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩ := X.basic_opens.mem_nhds_iff.mp h
    exact ⟨d,f,hf,hx,hsub⟩
  · rintro ⟨d,f,hf,hx,hsub⟩
    exact X.basic_opens.mem_nhds_iff.mpr ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩


theorem basis_nhds {s : Set X} (h : s ∈ X.nhds x) :
    ∃ d f, 0 < d ∧ f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  obtain ⟨d,f,hf,hx,hsub⟩ := X.mem_nhds.mp h
  refine ⟨_, _, Nat.succ_pos d, X.mul_mem hf (X.var_mem (X.lead x)), ?_, ?_⟩
  · simpa [var] using hx
  · intro y hy
    exact hsub ((mul_ne_zero_iff.mp hy).1)

theorem isOpen_support (hf : f ∈ X.forms d) : X.IsOpen (Function.support f) :=
  X.basic_opens.isOpen ⟨_,_,hf,rfl⟩

theorem isClosed_zero (hf : f ∈ X.forms d) : X.IsClosed {x | f x = 0} :=
  ⟨X.isOpen_support hf⟩

theorem eventually_ne_zero (hf : f ∈ X.forms d) (hx : f x ≠ 0) :
    ∀ᶠ y in X.nhds x, f y ≠ 0 :=
  (X.isOpen_support hf).mem_nhds hx

theorem isClosed_iff {s : Set X} :
    X.IsClosed s ↔ ∀ x, (∀ d f, f ∈ X.forms d → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s := by
  constructor
  · intro hs x hx
    by_contra hn
    obtain ⟨d,f,hf,hfx,hsub⟩ := X.mem_nhds.mp (hs.isOpen_compl.mem_nhds hn)
    refine hfx (hx d f hf (fun y hy => not_not.mp fun h => ?_))
    exact hsub h hy

  · intro hs
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hn => ?_⟩
    by_contra h
    refine hn (hs x fun d f hf hvan => not_not.mp fun hx => ?_)
    exact h (X.mem_nhds.mpr ⟨d,f,hf,hx,fun y hy hys => hy (hvan y hys)⟩)

namespace RegAt

variable {X}

theorem const (c : ℂ) : X.RegAt x (fun _ => c) :=
  ⟨0,1,X.one_mem,one_ne_zero,by rw [one_mul]; exact X.const_mem _⟩

theorem zero : X.RegAt x 0 := const 0

theorem one : X.RegAt x 1 := const 1

theorem add (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f + g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,X.mul_mem ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ (X.mul_mem haf hb) (X.mul_mem ha hbg)

theorem neg (h : X.RegAt x f) : X.RegAt x (-f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ⟨d,a,ha,hax,by rw [mul_neg]; exact Submodule.neg_mem _ haf⟩

theorem sub (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg


theorem mul (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f * g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,X.mul_mem ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]
  exact X.mul_mem haf hbg

theorem pow (h : X.RegAt x f) (n : ℕ) : X.RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem eventually (h : X.RegAt x f) : ∀ᶠ y in X.nhds x, X.RegAt y f := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact (X.eventually_ne_zero ha hax).mono fun y hy => ⟨d,a,ha,hy,haf⟩

theorem eventually_ne (h : X.RegAt x f) (hx : f x ≠ 0) :
    ∀ᶠ y in X.nhds x, f y ≠ 0 := by
  obtain ⟨_d,a,_ha,hax,haf⟩ := h
  exact (X.eventually_ne_zero haf (mul_ne_zero hax hx)).mono fun y hy =>
    (mul_ne_zero_iff.mp hy).2

end RegAt

theorem regAt_of_fraction {a b : X → ℂ} (ha : a ∈ X.forms d) (hb : b ∈ X.forms d)
    (hx : b x ≠ 0) (h : ∀ᶠ y in X.nhds x, b y * f y = a y) : X.RegAt x f := by

  obtain ⟨e,c,hc,hcx,hsub⟩ := X.mem_nhds.mp h
  refine ⟨_,_,X.mul_mem hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]
  exact X.mul_mem hc ha

theorem regAt_div (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) :=
  X.regAt_of_fraction hf hg hx ((X.eventually_ne_zero hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

theorem regAt_aff {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => X.aff y i j) :=
  X.regAt_div (X.var_mem j) (X.var_mem i) hx

namespace RegAt

variable {X}

theorem congr (h : X.RegAt x f) (k : f =ᶠ[X.nhds x] g) : X.RegAt x g := by
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  exact X.regAt_of_fraction haf ha hax (k.mono fun y hy => by rw [← hy]; rfl)


theorem inv (h : X.RegAt x f) (hx : f x ≠ 0) : X.RegAt x f⁻¹ := by
  have hev := h.eventually_ne hx
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  refine X.regAt_of_fraction ha haf (mul_ne_zero hax hx) (hev.mono fun y hy => ?_)
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hy, mul_one]

theorem div (h : X.RegAt x f) (k : X.RegAt x g) (hx : g x ≠ 0) : X.RegAt x (f / g) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv hx)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (h : ∀ i ∈ s, X.RegAt x (f i)) : X.RegAt x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RegAt

end SAV.PV

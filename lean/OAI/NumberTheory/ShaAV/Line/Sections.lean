module
public import OAI.NumberTheory.ShaAV.Line.Core

/-!
# Sections and the Picard group
-/

public section
noncomputable section

namespace SAV.PV
open Filter

variable {X : PV} {L M : X.Line} {x : X} {f g : X → ℂ}

namespace Line

namespace RegAt

theorem one (X : PV) (x : X) : (1 : X.Line).RegAt x 1 :=
  regAt_one.mpr (PV.RegAt.one ..)

theorem const (X : PV) (x : X) (c : ℂ) : (1 : X.Line).RegAt x (fun _ => c) :=
  regAt_one.mpr (PV.RegAt.const ..)

theorem scalar_mul (hf : X.RegAt x f) (hg : L.RegAt x g) : L.RegAt x (f * g) := by
  simpa only [one_mul] using (regAt_one.mpr hf).mul hg

theorem smul (hf : L.RegAt x f) (c : ℂ) : L.RegAt x (c • f) :=
  scalar_mul (f := fun _ => c) (PV.RegAt.const ..) hf

theorem neg (hf : L.RegAt x f) : L.RegAt x (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem sub (hf : L.RegAt x f) (hg : L.RegAt x g) : L.RegAt x (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem div (hf : L.RegAt x f) (hg : M.RegAt x g) (hne : g x ≠ 0) :
    (L / M).RegAt x (f / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

theorem pow (hf : L.RegAt x f) (n : ℕ) : (L ^ n).RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one X x
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {t : ι → X → ℂ}
    (h : ∀ i ∈ s, L.RegAt x (t i)) : L.RegAt x (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero L x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod {ι : Type*} {s : Finset ι} {A : ι → X.Line} {t : ι → X → ℂ}
    (h : ∀ i ∈ s, (A i).RegAt x (t i)) :
    (∏ i ∈ s, A i).RegAt x (∏ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one X x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem mul_iff (hg : M.RegAt x g) (hne : g x ≠ 0) :
    (L * M).RegAt x (f * g) ↔ L.RegAt x f := by
  refine ⟨fun h => ?_, fun h => h.mul hg⟩
  have h' := h.div hg hne
  rw [mul_div_cancel_right] at h'
  exact h'.congr ((hg.nz hne).mono fun _ hy => mul_div_cancel_right₀ _ hy)

theorem div_iff (hg : M.RegAt x g) (hne : g x ≠ 0) :
    (L / M).RegAt x (f / g) ↔ L.RegAt x f := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hg.inv hne).mul_iff (inv_ne_zero hne)

/-- Local trivialization test for sections. -/
theorem test (hg : L.RegAt x g) (hne : g x ≠ 0) :
    L.RegAt x f ↔ X.RegAt x (f / g) := by
  rw [← hg.div_iff hne, div_self', regAt_one]

end RegAt

/-- Global sections in pointwise bases. -/
@[expose] def Γ (L : X.Line) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x, L.RegAt x f}
  zero_mem' x := RegAt.zero L x
  add_mem' hf hg x := (hf x).add (hg x)
  smul_mem' c _ hf x := (hf x).smul c

theorem mem_Γ : f ∈ L.Γ ↔ ∀ x, L.RegAt x f := Iff.rfl

theorem one_mem (X : PV) : 1 ∈ (1 : X.Line).Γ :=
  fun x => RegAt.one X x

theorem const_mem (X : PV) (c : ℂ) : (fun _ => c) ∈ (1 : X.Line).Γ :=
  fun x => RegAt.const X x c

theorem mul_mem (hf : f ∈ L.Γ) (hg : g ∈ M.Γ) :
    f * g ∈ (L * M).Γ := fun x => (hf x).mul (hg x)

theorem pow_mem (hf : f ∈ L.Γ) (n : ℕ) :
    f ^ n ∈ (L ^ n).Γ := fun x => (hf x).pow n

theorem prod_mem {ι : Type*} {s : Finset ι} {A : ι → X.Line} {t : ι → X → ℂ}
    (h : ∀ i ∈ s, t i ∈ (A i).Γ) :
    (∏ i ∈ s, t i) ∈ (∏ i ∈ s, A i).Γ :=
  fun x => RegAt.prod (fun i hi => h i hi x)

theorem inv_mem (hf : f ∈ L.Γ) (hne : ∀ x, f x ≠ 0) :
    f⁻¹ ∈ (L⁻¹).Γ := fun x => (hf x).inv (hne x)

theorem div_mem (hf : f ∈ L.Γ) (hg : g ∈ M.Γ) (hne : ∀ x, g x ≠ 0) :
    f / g ∈ (L / M).Γ := fun x => (hf x).div (hg x) (hne x)

theorem isOpen_support (hf : f ∈ L.Γ) : X.IsOpen (Function.support f) := by
  letI := X.top
  exact isOpen_iff_mem_nhds.mpr (fun x hx => (hf x).nz hx)

theorem isClosed_eq_zero (hf : f ∈ L.Γ) : X.IsClosed {x | f x = 0} :=
  letI := X.top
  ⟨isOpen_support hf⟩

theorem eq_zero_of_dense (hf : f ∈ L.Γ) {s : Set X} (hs : X.Dense s)
    (h : ∀ x ∈ s, f x = 0) : f = 0 := by
  letI := X.top
  have : X.closure s ⊆ {x | f x = 0} :=
    (isClosed_eq_zero hf).closure_subset_iff.mpr (fun x hx => h x hx)
  exact funext fun x => this (hs x)

theorem eq_of_dense (hf : f ∈ L.Γ) (hg : g ∈ L.Γ) {s : Set X} (hs : X.Dense s)
    (h : ∀ x ∈ s, f x = g x) : f = g :=
  sub_eq_zero.mp (eq_zero_of_dense (L.Γ.sub_mem hf hg) hs
    (fun x hx => sub_eq_zero.mpr (h x hx)))

theorem dense_support (hX : X.Irred) (hf : f ∈ L.Γ) (hne : f ≠ 0) :
    X.Dense (Function.support f) := by
  letI := X.top
  haveI : IrreducibleSpace X := hX
  exact (isOpen_support hf).dense (Function.support_nonempty_iff.mpr hne)

theorem mul_ne_zero_of_mem (hX : X.Irred) (hf : f ∈ L.Γ) (hg : g ∈ M.Γ)
    (hne : f ≠ 0) (hne' : g ≠ 0) : f * g ≠ 0 := by
  intro h
  apply hne'
  exact eq_zero_of_dense hg (dense_support hX hf hne)
    (fun x hx => (mul_eq_zero.mp (congrFun h x)).resolve_left hx)

/-- A nowhere-vanishing section (line trivialization). -/
structure Unit (L : X.Line) (f : X → ℂ) : Prop where
  mem : f ∈ L.Γ
  ne (x : X) : f x ≠ 0

namespace Unit

theorem regAt (hf : L.Unit f) (x : X) : L.RegAt x f :=
  hf.mem x

theorem one (X : PV) : (1 : X.Line).Unit 1 :=
  ⟨one_mem X, fun _ => one_ne_zero⟩

theorem smul (hf : L.Unit f) {c : ℂ} (hc : c ≠ 0) : L.Unit (c • f) :=
  ⟨L.Γ.smul_mem _ hf.mem, fun x => mul_ne_zero hc (hf.ne x)⟩

theorem mul (hf : L.Unit f) (hg : M.Unit g) : (L * M).Unit (f * g) :=
  ⟨mul_mem hf.mem hg.mem, fun x => mul_ne_zero (hf.ne x) (hg.ne x)⟩

theorem inv (hf : L.Unit f) : (L⁻¹).Unit f⁻¹ :=
  ⟨inv_mem hf.mem hf.ne, fun x => inv_ne_zero (hf.ne x)⟩

theorem div (hf : L.Unit f) (hg : M.Unit g) : (L / M).Unit (f / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul hg.inv

theorem pow (hf : L.Unit f) (n : ℕ) : (L ^ n).Unit (f ^ n) :=
  ⟨pow_mem hf.mem n, fun x => pow_ne_zero n (hf.ne x)⟩

theorem zpow (hf : L.Unit f) (n : ℤ) : (L ^ n).Unit (f ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc]; exact (hf.pow _).inv

theorem cast (hf : L.Unit f) (h : L = M) : M.Unit f :=
  h ▸ hf

theorem mul_mem_iff (hg : M.Unit g) : f * g ∈ (L * M).Γ ↔ f ∈ L.Γ :=
  forall_congr' (fun x => (hg.regAt x).mul_iff (hg.ne x))

theorem map_iff (hf : (L / M).Unit f) : f * g ∈ L.Γ ↔ g ∈ M.Γ := by
  simpa only [mul_comm g f, mul_div_cancel] using
    (hf.mul_mem_iff (L := M) (f := g))

theorem map (hf : (L / M).Unit f) (hg : g ∈ M.Γ) : f * g ∈ L.Γ :=
  hf.map_iff.mpr hg

end Unit

end Line

private def trivialLines (X : PV) : Subgroup X.Line where
  carrier := {L | ∃ f, L.Unit f}
  one_mem' := ⟨1, Line.Unit.one X⟩
  mul_mem' := by rintro L M ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨_, hf.mul hg⟩
  inv_mem' := by rintro L ⟨f, hf⟩; exact ⟨_, hf.inv⟩

/-- Line bundles modulo isomorphism. -/
def Pic (X : PV) : Type := X.Line ⧸ trivialLines X

@[no_expose] instance : CommGroup X.Pic := inferInstanceAs (CommGroup (X.Line ⧸ trivialLines X))

/-- Line class. -/
def cls (X : PV) : X.Line →* X.Pic := QuotientGroup.mk' (trivialLines X)

theorem cls_eq_one_iff : X.cls L = 1 ↔ ∃ f, L.Unit f :=
  QuotientGroup.eq_one_iff (N := trivialLines X) L

theorem cls_eq_iff : X.cls L = X.cls M ↔ ∃ f, (L / M).Unit f := by
  rw [← cls_eq_one_iff, map_div, div_eq_one]

theorem cls_surjective (X : PV) : Function.Surjective X.cls :=
  QuotientGroup.mk'_surjective (trivialLines X)

theorem Line.Unit.cls_eq_one (hf : L.Unit f) : X.cls L = 1 :=
  cls_eq_one_iff.mpr ⟨_, hf⟩

theorem Line.Unit.cls_eq (hf : (L / M).Unit f) : X.cls L = X.cls M :=
  cls_eq_iff.mpr ⟨_, hf⟩

theorem Line.exists_unit (h : X.cls L = 1) (x : X) :
    ∃ f, L.Unit f ∧ f x = 1 := by
  obtain ⟨f, hf⟩ := cls_eq_one_iff.mp h
  exact ⟨_, hf.smul (inv_ne_zero (hf.ne x)), inv_mul_cancel₀ (hf.ne x)⟩

end SAV.PV

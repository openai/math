module

public import OAI.NumberTheory.Langlands.Study.StudyWittBasic

/-!
# Operations on regular module functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open BLine Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p))))

variable {S V}
  {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]

theorem mRegOn_const (m : M) : S.MRegOn V (fun _ ↦ m) := by
  simpa only [one_smul] using MRegOn.atom (wRegOn_const (S := S) (V := V) 1) m

theorem WRegOn.mRegOn {w : K → A} (h : S.WRegOn V w) : S.MRegOn V w := by
  simpa using MRegOn.atom h (1 : A)

namespace MRegOn

variable {f g : Tilt p (Cp p) → M}

theorem mono (hf : S.MRegOn V f) {U} (h : U ⊆ V) : S.MRegOn U f := by
  induction hf with
  | atom hw m => exact atom (hw.mono h) m
  | add _ _ i j => exact i.add j
  | congr _ he i => exact i.congr (fun x hx ↦ he x (h hx))

theorem map (hf : S.MRegOn V f) (l : M →ₗ[A] N) : S.MRegOn V (fun z ↦ l (f z)) := by
  induction hf with
  | atom hw m =>
    simp only [map_smul]
    exact atom hw _
  | add _ _ i j =>
    simp only [map_add]
    exact i.add j
  | congr _ he i => exact i.congr (fun x hx ↦ (he x hx).mono (fun z h ↦ congrArg l h))


theorem neg (hf : S.MRegOn V f) : S.MRegOn V (fun z ↦ -f z) := hf.map (-LinearMap.id)

theorem sub (hf : S.MRegOn V f) (hg : S.MRegOn V g) :
    S.MRegOn V (fun z ↦ f z - g z) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem wRegOn {w : K → A} (h : S.MRegOn V w) (hV : V ⊆ S.region) :
    S.WRegOn V w := by
  induction h with
  | atom hw m => exact hw.mul (wRegOn_const m)
  | add _ _ i j => exact i.add j
  | congr _ he i => exact i.congr hV he

theorem smul {w : K → A} (hf : S.MRegOn V f) (hw : S.WRegOn V w) :
    S.MRegOn V (fun z ↦ w z • f z) := by
  induction hf with
  | atom ht m =>
    simp only [← mul_smul]
    exact atom (hw.mul ht) _
  | add _ _ i j =>
    simp only [smul_add]
    exact i.add j
  | congr _ he i => exact i.congr (fun x hx ↦
      (he x hx).mono (fun z h ↦ congrArg (w z • ·) h))

theorem map₂ (hf : S.MRegOn V f) {g : K → N} (hg : S.MRegOn V g) (l : M →ₗ[A] N →ₗ[A] P) :
    S.MRegOn V (fun z ↦ l (f z) (g z)) := by
  induction hf with
  | atom hw m =>
    simp only [map_smul, LinearMap.smul_apply]
    exact (hg.map _).smul hw
  | add _ _ i j =>
    simp only [map_add, LinearMap.add_apply]
    exact i.add j
  | congr _ he i => exact i.congr (fun x hx ↦
      (he x hx).mono (fun z h ↦ congrArg (l · (g z)) h))

theorem app {l : K → M →ₗ[A] N} (hl : S.MRegOn V l) (hf : S.MRegOn V f) :
    S.MRegOn V (fun z ↦ l z (f z)) := hl.map₂ hf LinearMap.id

theorem comp {l : K → N →ₗ[A] P} {r : K → M →ₗ[A] N}
    (hl : S.MRegOn V l) (hr : S.MRegOn V r) :
    S.MRegOn V (fun z ↦ (l z).comp (r z)) := hl.map₂ hr (LinearMap.llcomp ..)

theorem lift (hf : S.MRegOn V f) {l : N →ₗ[A] M} (hl : Function.Surjective l) :
    ∃ g : K → N, S.MRegOn V g ∧ ∀ z, l (g z) = f z := by
  classical
  induction hf with
  | atom hw m =>
    obtain ⟨n, rfl⟩ := hl m
    exact ⟨_, atom hw n, fun z ↦ map_smul ..⟩
  | add _ _ i j =>
    obtain ⟨_,h1,h1'⟩ := i
    obtain ⟨_,h2,h2'⟩ := j
    exact ⟨_, h1.add h2, fun z ↦ by rw [map_add,h1',h2']⟩
  | @congr f g _ he i =>
    obtain ⟨a,h1,h1'⟩ := i
    choose b hb using hl
    refine ⟨fun z ↦ if f z = g z then a z else b (g z), h1.congr ?_, ?_⟩
    · intro x hx; filter_upwards [he x hx] with z hz using (ite_eq_left hz).symm
    · intro z; beta_reduce; split <;> simp_all

end MRegOn

theorem mRegOn_sum {ι : Type*} {s : Finset ι} {f : ι → K → M}
    (h : ∀ i ∈ s, S.MRegOn V (f i)) : S.MRegOn V (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact mRegOn_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj ↦ h j (by simp [hj])))

theorem mRegOn_pi {ι : Type*} [Finite ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module A (Q i)] {f : K → (i : ι) → Q i}
    (h : ∀ i, S.MRegOn V (fun z ↦ f z i)) : S.MRegOn V f := by
  classical
  cases nonempty_fintype ι
  let l (i : ι) : Q i →ₗ[A] ((i : ι) → Q i) := LinearMap.single _ _ i
  have he : (fun z ↦ ∑ i, l i (f z i)) = f := by
    funext z
    simp [l, Finset.univ_sum_single]
  rw [← he]
  exact mRegOn_sum (fun i _ ↦ (h i).map _)

theorem mRegOn_prodMk {f : K → M} {g : K → N} (hf : S.MRegOn V f) (hg : S.MRegOn V g) :
    S.MRegOn V (fun z ↦ (f z,g z)) := by
  simpa using (hf.map (LinearMap.inl A M N)).add (hg.map (LinearMap.inr A M N))

section
variable {T : Type*} [Ring T] [Algebra (AinfC p) T] {f g : Tilt p (Cp p) → T}

theorem WRegOn.algebraMap {w : K → A} (h : S.WRegOn V w) :
    S.MRegOn V (fun z ↦ algebraMap A T (w z)) :=
  h.mRegOn.map (Algebra.linearMap A T)

theorem MRegOn.mul (hf : S.MRegOn V f) (hg : S.MRegOn V g) :
    S.MRegOn V (fun z ↦ f z * g z) := hf.map₂ hg (LinearMap.mul A T)

theorem MRegOn.pow (hf : S.MRegOn V f) (n : ℕ) :
    S.MRegOn V (fun z ↦ f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact mRegOn_const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end

theorem mRegOn_prod {T : Type*} [CommRing T] [Algebra (AinfC p) T]
    {ι : Type*} {s : Finset ι} {f : ι → K → T}
    (h : ∀ i ∈ s, S.MRegOn V (f i)) : S.MRegOn V (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact mRegOn_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))

end OAI.NumberTheory.Langlands.Study

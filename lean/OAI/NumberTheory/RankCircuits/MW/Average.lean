/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {I J : Obj.{0}}

/-- Uniform average of a legal function into `G.R`. -/
abbrev avg [HFinite I] [Nonempty I] : (I → G.R) → G.R :=
  rexpect (HDist.unif I)

scoped instance [n : Nonempty J] : Nonempty ((I ⟶ᵢ J).El) := by
  standardize with n
  infer_instance

section
variable [HFinite I] [Nonempty I]

theorem sum_avg [G.Small I] (f : I → G.R) (hf : Legal f := by legal) :
    Scale.sum f = G.res (hcard I) * avg f := by
  rw [avg, rexpect_unif hf]
  cash only [G.small_card_pos I]

theorem avg_approx [Testable I] {f : I → G.R} {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i, g i =ₐ[G.v] ↑(f i)) :
    hexpect (HDist.unif I) g =ₐ[G.v] ↑(avg f) :=
  reval_approx (HDist.measure (HDist.unif I)) (f := f) hg h

theorem avg_perm [Testable I] (σ : I → I) (bij : Function.Bijective σ) (f : I → G.R)
    (ls : Legal σ := by legal) (hf : Legal f := by legal) :
    avg (fun i => f (σ i)) = avg f := by
  obtain ⟨s,rfl⟩ := ls.internal
  obtain ⟨g,h⟩ := hf.approxRes
  have e : hexpect (HDist.unif I) (fun i => g (s i)) = hexpect (HDist.unif I) g := by
    unfold Function.Bijective Function.Injective Function.Surjective at bij
    standardize with bij
    let := Fintype.ofFinite I
    have h : Function.Bijective s := bij
    rw [FProb.eval_uniform,FProb.eval_uniform]
    congr 1
    exact Equiv.sum_comp (Equiv.ofBijective s h) g
  rtrop only [e,avg_approx (by legal) h,avg_approx (by legal) (fun i => h (s i))]

end

open scoped Classical in
@[internal] def replace (α : I ⟶ᵢ J) (i : I) (j : J) : I ⟶ᵢ J :=
  ★(Function.update α i j)

@[simp] theorem replace_here (α : I ⟶ᵢ J) (i : I) (j : J) :
    replace α i j i = j := by standardize; simp

@[simp] theorem replace_other (α : I ⟶ᵢ J) {i k : I} (j : J) (ne : k ≠ i) :
    replace α i j k = α k := by standardize with ne; simp [ne]

section
open scoped Classical
private theorem std_resample {A B : Type}
    (i : A) (f : (A → B) → ℝ)
    [Fintype (A → B)] [Fintype B] :
    ∑ α, ∑ j, f (Function.update α i j) = ∑ α, ∑ _ : B, f α := by
  let t : ((A → B) × B) → ((A → B) × B) :=
    fun (α,j) => (Function.update α i j, α i)
  have ht : Function.Involutive t := by
    rintro ⟨α,j⟩
    simp [t]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (Equiv.ofBijective t ht.bijective) (fun x => f x.1)

theorem resample [Testable J] [Testable (I ⟶ᵢ J)] [HFinite I] [HFinite J] [Nonempty J] (i : I)
    (f : (I ⟶ᵢ J) → G.R) (hf : Legal f := by legal) :
    avg f = avg (fun α => avg (fun j => f (replace α i j))) := by
  obtain ⟨g,h⟩ := hf.approxRes
  have e :
      hexpect (HDist.unif _) (fun α => hexpect (HDist.unif J) (fun j => g (replace α i j))) =
      hexpect (HDist.unif _) (fun α => hexpect (HDist.unif J) (fun _ => g α)) := by
    standardize
    let := Fintype.ofFinite (I → J)
    let := Fintype.ofFinite J
    simp only [FProb.eval_uniform]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [std_resample]

  have ec (α : I ⟶ᵢ J) : hexpect (HDist.unif J) (fun _ => g α) = g α := by
    standardize; simp
  simp_rw [ec] at e
  rtrop (canonDepth := 1) only [e, avg_approx (by legal) h,
    avg_approx (by legal) (fun α => avg_approx (by legal) (fun j => h (replace α i j)))]

end

section
variable [HFinite I] [Nonempty I]

theorem avg_range [Testable I] {f : I → G.R} (hf : Legal f) : ∃ i j, f i ≤ avg f ∧ avg f ≤ f j := by
  obtain ⟨i,h⟩ := hf.exists_min
  obtain ⟨j,k⟩ := hf.exists_max
  exact ⟨i,j,by focus_sum; exact h,by focus_sum; exact k⟩

theorem avg_grow [Testable I] {s x} {f : I → G.R} (h : ∀ i, f i ≼ₐ[s] x) (hf : Legal f := by legal) :
    avg f ≼ₐ[s] x := by
  obtain ⟨i,j,r⟩ := avg_range hf
  trop only [h i,h j,r]

theorem avg_much [Testable I] {s x} {f : I → G.R} (h : ∀ i, f i ≺ₐ[s] x) (hf : Legal f := by legal) :
    avg f ≺ₐ[s] x := by
  obtain ⟨i,j,r⟩ := avg_range hf
  trop only [h i,h j,r]

end

end OAI.NumberTheory.RankCircuits.MW

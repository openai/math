module

public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps

/-!
# Eight unimodular matrices

P4: strengthening the requests (even dimensions).
-/

public section
namespace OAI.NumberTheory.Langlands.MatIso
open Finset

variable {I : Type*}

private def Whole (M : Matrix I I ℚ) := ∀ i j, ∃ a : ℤ, (a:ℚ) = M i j

private theorem denominator [Finite I] (M : Matrix I I ℚ) :
    ∃ (q : ℚ) (N : Matrix I I ℚ), Whole N ∧ M = q • N := by
  let := Fintype.ofFinite I
  let f (p : I × I) := (M p.1 p.2).den
  let D := ∏ p, f p
  have d0 : D ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => Rat.den_ne_zero _)
  have d : (D : ℚ) ≠ 0 := by exact_mod_cast d0
  refine ⟨(D:ℚ)⁻¹, (D:ℚ) • M, ?_, (inv_smul_smul₀ d M).symm⟩
  intro i j
  obtain ⟨a,ha⟩ : (M i j).den ∣ D := dvd_prod_of_mem f (mem_univ (i,j))
  refine ⟨(M i j).num * a, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, ha, Nat.cast_mul, mul_right_comm,
    Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

private theorem offset [Fintype I] {M : Matrix I I ℚ}
    (w : Whole M) (h : M * M = 0) :
    ∃ u v : MatIso I I, u.Unimod ∧ v.Unimod ∧ M = u.mat - v.mat := by
  classical
  let u : MatIso I I := ofInverse (1+M) (1-M)
    (by rw [mul_sub, mul_one, add_mul, one_mul, h, add_zero, add_sub_cancel_right])
    (by rw [sub_mul, one_mul, mul_add, mul_one, h, add_zero, add_sub_cancel_right])
  have one : Whole (1 : Matrix I I ℚ) := by
    intro i j
    exact ⟨if i = j then 1 else 0, by simp [Matrix.one_apply]⟩
  refine ⟨u,refl I,⟨?_, ?_⟩,unimod_refl, ?_⟩
  · intro i j
    obtain ⟨a,ha⟩ := one i j
    obtain ⟨b,hb⟩ := w i j
    exact ⟨a+b, by rw [Int.cast_add, ha, hb]; rfl⟩
  · intro i j
    obtain ⟨a,ha⟩ := one i j
    obtain ⟨b,hb⟩ := w i j
    exact ⟨a-b, by rw [Int.cast_sub, ha, hb]; rfl⟩
  · rw [mat_refl, show u.mat = 1+M from rfl, add_sub_cancel_left]

private theorem quadrant [Fintype I] {M : Matrix I I ℚ} (w : Whole M)
    (c : I → Bool) (s : Equiv.Perm I) (hs : ∀ i, c (s i) ≠ c i)
    (a b : Bool) (h : ∀ i j, M i j ≠ 0 → c i = a ∧ c j = b) :
    ∃ u v : MatIso I I, u.Unimod ∧ v.Unimod ∧ M = u.mat - v.mat := by
  let t := if a = b then s else Equiv.refl I
  have ht (i) (hi : c i = b) : c (t i) ≠ a := by
    by_cases e : a = b
    · simpa [t,e,hi] using hs i
    · simp [t,e,hi,Ne.symm e]
  let N := Matrix.of (fun i j => M (t i) j)
  have hh : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    apply Fintype.sum_eq_zero
    intro k
    by_contra hz
    have hb := (h _ _ (show M (t i) k ≠ 0 from left_ne_zero_of_mul hz)).2
    have ha := (h _ _ (show M (t k) j ≠ 0 from right_ne_zero_of_mul hz)).1
    exact ht k hb ha
  obtain ⟨u,v,p,q,r⟩ := offset (M := N) (fun i j => w _ _) hh
  refine ⟨u.pull (Equiv.refl _) t.symm, v.pull (Equiv.refl _) t.symm,
    p.pull .., q.pull .., ?_⟩
  ext i j
  change M i j = (u.mat - v.mat) (t.symm i) j
  rw [← r]
  simp [N]

/-- In even dimension every rational matrix uses only eight integral
unimodular matrices. -/
theorem eight_unimod [Finite I] {J : Type*} (e : I ≃ Bool × J) (M : Matrix I I ℚ) :
    ∃ (u v : Bool × Bool → MatIso I I) (q : ℚ), (∀ p, (u p).Unimod) ∧ (∀ p, (v p).Unimod) ∧
      M = q • ∑ p, ((u p).mat - (v p).mat) := by
  let := Fintype.ofFinite I
  obtain ⟨q,N,w,hN⟩ := denominator M
  let c i := (e i).1
  let f : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  let s := e.trans ((f.prodCongr (Equiv.refl _)).trans e.symm)
  have hs (i) : c (s i) ≠ c i := by
    change (e (e.symm (!(c i), (e i).2))).1 ≠ c i
    simp
  let B (p : Bool × Bool) := Matrix.of (fun i j => if (c i, c j) = p then N i j else 0)
  have wb p : Whole (B p) := by
    intro i j
    simp only [B,Matrix.of_apply]
    by_cases h : (c i,c j) = p
    · simpa only [ite_eq_left h] using w i j
    · exact ⟨0, by rw [ite_eq_right h, Int.cast_zero]⟩
  have hb p i j (h : B p i j ≠ 0) : c i = p.1 ∧ c j = p.2 := by
    rcases p with ⟨x,y⟩
    simp [B] at h
    exact ⟨h.1, h.2.1⟩
  choose u v pu pv he using fun p => quadrant (wb p) c s hs _ _ (hb p)
  refine ⟨u,v,q,pu,pv,hN.trans ?_⟩
  congr 1
  ext i j
  simp [← he, Matrix.sum_apply, B]

end OAI.NumberTheory.Langlands.MatIso

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Crate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Skins

/-!
# Words in integral coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Matrix

namespace Crate

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [LocalFld K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (C : Crate p K)


private theorem descent {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (f : A →+ B) (g : A →+ D) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : ∃ e : B ≃+ D, ∀ x, e (f x) = g x := by
  have hf' := hf
  choose i hi using hf
  let e (b) := g (i b)
  have he (x) : e (f x) = g x := (h _ _).mp (hi _)
  have inj : Function.Injective e := by
    intro a b h'
    simpa only [hi] using (h _ _).mpr h'
  have surj : Function.Surjective e := fun d => by
    obtain ⟨x, rfl⟩ := hg d
    exact ⟨_, he x⟩
  have add (a b) : e (a+b) = e a + e b := by
    obtain ⟨x, rfl⟩ := hf' a
    obtain ⟨y, rfl⟩ := hf' b
    rw [← map_add, he, he, he, map_add]
  exact ⟨⟨.ofBijective e ⟨inj, surj⟩, add⟩, he⟩

variable (p K) in
theorem res : (resChar K).val = p := by
  have : resChar K = resChar ℚ_[p] := by
    rw [resChar_eq_iff, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap,
      norm_one, mul_one, ← resChar_eq_iff]
  rw [this, resChar_padic]

private theorem spool_eq (b : ℕ) (x y : ℤ_[p]) :
    spool b x = spool b y ↔ (p : ℤ_[p])^b ∣ x - y := by
  have h := Word.mk_eq_iff_dvd (K := ℚ_[p]) (n := b) (x := x) (y := y)
  rw [resChar_padic] at h
  exact h

theorem exists_stencil (b : ℕ) :
    ∃ e : Word K b ≃+ (C.I → ReelDigit p b), ∀ x, e (Word.mk b x) = spool b ∘ C.v x := by
  let g : integers K →+ (C.I → ReelDigit p b) := {
    toFun x := spool b ∘ C.v x
    map_zero' := funext fun i => by simp
    map_add' x y := funext fun i => by simp
  }
  have hg : Function.Surjective g := by
    intro z
    refine ⟨C.v.symm (fun i => Word.out (z i)), ?_⟩
    change spool b ∘ C.v (C.v.symm _) = z
    erw [AddEquiv.apply_symm_apply]
    exact funext fun i => Word.mk_out _
  apply descent (Word.mk b).toAddMonoidHom g Word.mk_surjective hg
  intro x y
  change Word.mk b x = Word.mk b y ↔ spool b ∘ C.v x = _
  rw [Word.mk_eq_iff_dvd, res p K, funext_iff]
  change _ ↔ ∀ i, spool b (C.v x i) = spool b (C.v y i)
  simp only [spool_eq, dvd_def, ← Nat.cast_pow, ← nsmul_eq_mul]
  constructor
  · rintro ⟨w, hw⟩ i
    exact ⟨C.v w i, congrFun (by rw [← map_sub, hw, map_nsmul] :
      C.v x - C.v y = p^b • C.v w) i⟩
  · intro h
    choose v hv using h
    refine ⟨C.v.symm v, C.v.injective ?_⟩
    rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply]
    exact funext hv

def stencil (b : ℕ) := (C.exists_stencil b).choose

variable {b k : ℕ}

theorem stencil_mk (x : integers K) :
    C.stencil b (Word.mk b x) = spool b ∘ C.v x :=
  (C.exists_stencil b).choose_spec x

theorem trim_stencil (h : k ≤ b) (x : Word K b) :
    trim h (C.stencil b x) = C.stencil k (Word.reduce h x) := by
  obtain ⟨x, rfl⟩ := Word.mk_surjective x
  rw [Word.reduce_mk, stencil_mk, stencil_mk]
  rfl

theorem stencil_mul (x : integers K) (w : Word K b) :
    C.stencil b (Word.mk b x * w) = (C.σ x).map (spool b) *ᵥ C.stencil b w := by
  obtain ⟨y, rfl⟩ := Word.mk_surjective w
  rw [← map_mul, stencil_mk, stencil_mk, ← σ_mulVec]
  exact funext fun i => RingHom.map_mulVec ..

end Crate

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Clearing

/-!
# Algebraic input to return

Given that an eigenvalue fails integrality, growth, or semisimplicity
at saturation, we choose songs isolating it. Their values at successive
Weil shifts are related via a Jordan matrix. This triggers the long-wait
saving.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField Filter Polynomial ArithmeticGeometry.Langlands.Word

variable {G E K ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Fintype ι]
  {S : Script G E} {V : Voice S K ι}

namespace Voice

variable {a : E} {p q f : E[X]} {c : ℕ} (hv : V.Good)

theorem Moves.scale (m : V.Moves p q a c) (x : E) :
    V.Moves (C x * p) (C x * q) a c := by
  intro k g
  rw [song_C_mul,song_C_mul,song_C_mul,m]
  rw [smul_comm (V.c.emb x), smul_add (V.c.emb x),
    smul_comm (V.c.emb x) (((k*c:ℕ)):K)]

theorem op_sub (V : Voice S K ι) (p q) : V.op (p-q) = V.op p - V.op q := by simp [op]

include hv

private theorem step_sub (p : E[X]) (a : E) (g : G) :
    V.song p (S.w*g) - V.c.emb a • V.song p g =
      V.op ((X - C a)*p) (V.wind.row g) := by
  rw [sub_mul, mul_comm X, op_sub, op_mul, op_C_mul, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply, song, song]
  have e : V.op X (V.wind.row g) = V.wind.row (S.w*g) := by
    simpa [op] using (hv.shift_act 1 g).symm
  rw [e]

theorem moves (hp : V.op ((X - C a)*p) = 0)
    (hq : V.op ((X - C a)*q) = V.c.emb a • (c : K) • V.op p) :
    V.Moves p q a c := by
  have sp (g) : V.song p (S.w*g) = V.c.emb a • V.song p g := by
    apply sub_eq_zero.mp
    rw [step_sub hv,hp,LinearMap.zero_apply]
  have sq (g) : V.song q (S.w*g) =
      V.c.emb a • (V.song q g + (c : K) • V.song p g) := by
    rw [smul_add, ← sub_eq_iff_eq_add', step_sub hv, hq]
    rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro g
    rw [pow_succ, mul_assoc, ih, sq, sp, pow_succ, mul_smul]
    rw [smul_comm _ (V.c.emb a), ← smul_add, add_assoc, ← add_smul]
    rw [Nat.succ_mul, Nat.cast_add, add_comm (c:K)]

omit hv

/-- The information we need from geometry. -/
def Free (V : Voice S K ι) : Prop :=
  ∀ p q, Whole p → Whole q → V.Bounces p q → V.op p = 0

namespace Free

variable (free : V.Free) (hf : f.map V.c.emb = V.wind.mu)
include free hv

theorem kills (main : V.Moves p p a 0) (m : V.Moves p q a c)
    (save : ∀ D, ∀ᶠ n in atTop, Saved S.speed D n a c) : V.op p = 0 := by
  obtain ⟨d,pos,hp,hq⟩ := clear_two p q
  have z := free _ _ hp hq
    (((main.scale d).clears hv hp hp).bounces ((m.scale d).clears hv hp hq) save)
  rw [op_C_mul] at z
  exact (smul_eq_zero.mp z).resolve_left (by rw [map_eq_zero]; exact_mod_cast pos.ne')

include hf

private theorem edge (e : f = (X - C a)*p)
    (hq : V.op ((X - C a)*q) = V.c.emb a • (c : K) • V.op p)
    (save : ∀ D, ∀ᶠ n in atTop, Saved S.speed D n a c) : False := by
  have ann : V.op ((X - C a)*p) = 0 := by rw [← e, op, hf, minpoly.aeval]
  have z := kills hv free (moves hv ann (by simp [ann])) (moves hv ann hq) save
  have fn : f ≠ 0 := fun eq ↦ (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    ((hf.symm.trans (by rw [eq, Polynomial.map_zero])))
  have pn : p ≠ 0 := fun eq ↦ fn (by rw [e,eq,mul_zero])
  have d : f.map V.c.emb ∣ p.map V.c.emb := hf.symm ▸ minpoly.dvd _ _ z
  have h := natDegree_le_of_dvd d (by simpa)
  rw [natDegree_map_eq_of_injective V.c.emb.injective,
    natDegree_map_eq_of_injective V.c.emb.injective,
    e, natDegree_mul (X_sub_C_ne_zero _) pn, natDegree_X_sub_C] at h
  omega

theorem root (hr : f.IsRoot a) :
    IsIntegral ℤ a ∧ (∀ σ : E →+* ℂ, ‖σ a‖ ≤ S.speed) ∧
      ((∀ σ : E →+* ℂ, ‖σ a‖ = S.speed) → f.rootMultiplicity a ≤ 1) := by
  obtain ⟨p,e⟩ := dvd_iff_isRoot.mpr hr
  have fail := edge (q := 0) (c := 0) hv free hf e (by simp [op])
  refine ⟨?_,?_,?_⟩
  · by_contra bad
    exact fail fun _ ↦ Saved.pole S.speed_pos
      (fun eq : a = 0 ↦ bad (eq ▸ isIntegral_zero)) bad _ 0
  · intro σ
    by_contra! bad
    have nz : a ≠ 0 := by rintro rfl; simpa using S.speed_pos.trans bad
    exact fail fun _ ↦ Saved.overflow S.speed_pos nz σ bad _ 0
  · intro h
    by_contra! rep
    obtain ⟨g,hg⟩ : (X - C a)^2 ∣ f :=
      (pow_dvd_pow _ rep).trans (pow_rootMultiplicity_dvd ..)
    rw [pow_two,mul_assoc] at hg
    refine edge (q := C a * g) hv free hf hg ?_ (Saved.jordan S.speed_pos h)
    rw [mul_left_comm, op_C_mul, Nat.cast_one, one_smul]

end Free
end Voice
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

module
public import OAI.NumberTheory.RankCircuits.EC.Fiber
public import OAI.NumberTheory.RankCircuits.EC.Coin

/-!
# Guard by torsion translate

At a test prime, reductions of main points have order dividing
`count * mainN`. Thus a translate by a high-order torsion point
always has rho 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes}

lemma Red.rat_fixed {e : ℂ ≃+* Cp p} {q : ℚ} {x}
    (h : Red e q x) : x ^ p.val = x := by
  have eq := (h.mul (Red.nat e q.den)).transfer (Red.int e q.num)
    (by rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)])
  have cop : IsCoprime (q.num : RF p) (q.den : RF p) := by
    simpa using q.isCoprime_num_den.map (Int.castRingHom (RF p))
  have u : (q.den : RF p) ≠ 0 := by
    intro hz
    rw [←eq,hz] at cop
    simp at cop
  exact mul_right_cancel₀ u (by
    rw [eq, ← frobenius_def]
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (frobenius (RF p) p.val) eq)

namespace Base

variable (E : Base) {P : Pt}

lemma seed_x (hp : P ∈ E.seed) : ∃ x : ℚ, (x : ℂ) = E.T.x P :=
  exists_of_fixed (algebraMap ℚ ℂ) fun g _ ↦ by rw [←E.auto_x,E.seed_fixed g P hp]

lemma seed_y (hp : P ∈ E.seed) : ∃ y : ℚ, (y : ℂ) = E.T.y P :=
  exists_of_fixed (algebraMap ℚ ℂ) fun g _ ↦ by rw [←E.auto_y,E.seed_fixed g P hp]

lemma seed_frob (h : E.Good p) (e) (hp : P ∈ E.seed) :
    h.frob (h.reduce e P) = h.reduce e P := by
  rcases eq_or_ne (h.reduce e P) 0 with he|ne
  · rw [he,map_zero]
  rw [h.frob_fixed]
  obtain ⟨x,hx⟩ := E.seed_x hp
  obtain ⟨y,hy⟩ := E.seed_y hp
  have he := (h.reduce_ne e P).mp ne
  have sx := h.red_x e he
  have sy := h.red_y e he
  rw [←hx] at sx
  rw [←hy] at sy
  exact ⟨sx.rat_fixed,sy.rat_fixed⟩

lemma reduce_level (h : E.Good p) (e) {n} (hp : P ∈ E.level n) :
    (n * E.count p) • h.reduce e P = 0 := by
  rw [mul_comm, mul_smul, ←map_nsmul]
  exact h.count_fixed (E.seed_frob h e hp)

end Base

namespace Job

variable {E : Env} {J : Job E} {P Q : Pt}

lemma Test.good (hp : J.Test p) : E.Good p := E.clean_good p hp.1

lemma reduce_grid_ne (J : Job E) (clean : p ∉ E.bad)
    (h : E.Good p) (e) (hq : Q ∈ grid J.fullN) :
    h.reduce e Q = 0 ↔ Q = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz,map_zero]⟩
  by_contra ne
  exact (h.reduce_ne e Q).mpr
    (E.rho_grid_unit _ (J.clean_unit _ clean) hq ne) hz

lemma reduce_grid_inj (J : Job E) (clean : p ∉ E.bad)
    (h : E.Good p) (e) (hp : P ∈ grid J.fullN) (hq : Q ∈ grid J.fullN) :
    h.reduce e P = h.reduce e Q ↔ P = Q := by
  rw [←sub_eq_zero, ← map_sub, J.reduce_grid_ne clean h e ((grid _).sub_mem hp hq), sub_eq_zero]

/-- Protected by a high-order torsion point. -/
def Buoy (J : Job E) (P : Pt) : Prop :=
  ∃ T ∈ grid J.fullN, P-T ∈ J.main ∧
    ∀ c : ℕ, 0 < c → c ≤ 2 * J.d^2 → (J.mainN*c) • T ≠ 0

namespace Buoy

lemma full (h : J.Buoy P) : P ∈ J.full := by
  obtain ⟨T,m,f,_⟩ := h
  rw [← sub_add_cancel P T]
  exact J.full.add_mem (J.main_full f) (E.grid_level _ m)

lemma off (h : J.Buoy P) : P ∉ J.main := by
  obtain ⟨T,m,f,q⟩ := h
  intro hp
  have t : T ∈ J.main := by simpa using J.main.sub_mem hp f
  apply q 1 (by decide) (Nat.succ_le_iff.mpr (by have := J.d_pos; positivity))
  rw [mul_one]
  exact E.grid_of_level t (torsion_of_grid m)

lemma ne (h : J.Buoy P) : P ≠ 0 := fun e ↦ h.off (e.symm ▸ J.main.zero_mem)

lemma neg (h : J.Buoy P) : J.Buoy (-P) := by
  obtain ⟨T,m,f,q⟩ := h
  exact ⟨-T,(grid _).neg_mem m,by convert J.main.neg_mem f using 1; abel_nf,
    fun c a b ↦ by rw [smul_neg,neg_ne_zero]; exact q c a b⟩

lemma auto (h : J.Buoy P) (g) : J.Buoy (E.auto g P) := by
  obtain ⟨T,m,f,q⟩ := h
  exact ⟨E.auto g T, (E.auto_grid g).mpr m, by rwa [←map_sub,J.auto_main],
    fun c a b ↦ by simpa [←map_nsmul] using q c a b⟩

lemma add (h : J.Buoy P) (m : Q ∈ J.main) : J.Buoy (P+Q) := by
  obtain ⟨T,u,f,q⟩ := h
  exact ⟨T,u,by rw [add_sub_right_comm]; exact J.main.add_mem f m, q⟩

lemma add_left (h : J.Buoy P) (m : Q ∈ J.main) : J.Buoy (Q+P) :=
  add_comm P Q ▸ h.add m

lemma sub (h : J.Buoy P) (m : Q ∈ J.main) : J.Buoy (P-Q) := by
  rw [sub_eq_add_neg]
  exact h.add (J.main.neg_mem m)

lemma sub_left (h : J.Buoy P) (m : Q ∈ J.main) : J.Buoy (Q-P) := by
  rw [sub_eq_add_neg]
  exact h.neg.add_left m

lemma rho (h : J.Buoy P) (hp : J.Test p) (e : ℂ ≃+* Cp p) :
    E.rho (.fin e) P = 1 := by
  rw [←hp.good.reduce_ne]
  obtain ⟨T,m,f,q⟩ := h
  intro hz
  apply q _ hp.good.count_pos (hp.good.count_bound.trans (by gcongr; exact hp.2))
  rw [← J.reduce_grid_ne hp.1 hp.good e ((grid _).nsmul_mem m _)]
  have z := E.reduce_level hp.good e f
  rw [map_sub,hz,zero_sub,smul_neg,neg_eq_zero,←map_nsmul] at z
  exact z

lemma delta (h : J.Buoy P) (hp : J.Test p) (e : ℂ ≃+* Cp p) :
    E.delta (.fin e) P = 1 := by mist only [h.rho hp e,E.slack_good e hp.good]

end Buoy

lemma nsmul_buoy (J : Job E) (n : ℕ) (hn : 0 < n) (hn' : 2*n ≤ J.d) :
    J.Buoy (n • J.b) := by
  refine ⟨_,(grid _).nsmul_mem J.b_full_grid n,by simp,?_⟩
  intro c a b
  rw [←mul_smul, mul_assoc,Ne,←addOrderOf_dvd_iff_nsmul_eq_zero]
  exact J.b_not_divides (mul_pos a hn) (by mist only [b,hn'])

lemma b_buoy (J : Job E) : J.Buoy J.b := by
  simpa using J.nsmul_buoy 1 (by decide) ((by decide : 2*1 ≤ 100).trans J.d_large)

end Job
end OAI.NumberTheory.RankCircuits.EC

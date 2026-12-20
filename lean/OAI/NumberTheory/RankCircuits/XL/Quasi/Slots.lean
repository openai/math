module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Price

/-!
# Arithmetic sample slots

Under degree and size bounds, a small set of samples detects exact equality
of all the integer samples in a finite table. Uses ultrametric sampling
on approximants then integer rigidity. Pigeonhole combinations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries CongruenceSubgroup

namespace Gauge

variable {g : Gauge} {z : ℤ}

lemma ball_mod (h : (z:ℂ) ∈ g.ball 1) : (g.p.val : ℤ) ∣ z := by
  by_contra hn
  obtain ⟨a,b,e⟩ := (Nat.prime_iff_prime_int.mp g.p.property).coprime_iff_not_dvd.mpr hn
  have p : (g.p.val:ℂ) ∈ g.ball 1 := by simp [mem_ball,radius,g.hp]
  have o := add_mem (ball_mul (g.ball_int a) p) (ball_mul (g.ball_int b) h)
  rw [show (_:ℂ) + _ = 1 by exact_mod_cast e, mem_ball, map_one, radius, zero_add, pow_one] at o
  exact (inv_lt_one_of_one_lt₀ g.pp).not_ge o

lemma rigid {m : ℕ} (h : (z:ℂ) ∈ g.ball m) (hz : |z| < 2^m) : z = 0 := by
  induction m generalizing z with
  | zero => rw [pow_zero, abs_lt] at hz; omega
  | succ m ih =>
    rw [mem_ball,radius] at h
    obtain ⟨w,rfl⟩ := ball_mod (mem_ball.mpr (h.trans
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ g.pp.le) (by omega))))
    rw [Int.cast_mul, Int.cast_natCast, map_mul, g.hp, pow_succ',
      mul_le_mul_iff_right₀ (by have := g.pp; positivity)] at h
    rw [abs_mul, Nat.abs_cast, pow_succ'] at hz
    rw [ih (mem_ball.mpr h) ((mul_lt_mul_iff_right₀ (show (0:ℤ) < 2 by decide)).mp
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast g.p.property.two_le) (abs_nonneg w)).trans_lt
        hz)), mul_zero]

def seats (g : Gauge) (d m : ℕ) :=
  (indexCost Γ(g.N) + 1) * (g.C * (d+m) + 1)^3

abbrev Page (b n : ℕ) := Fin (b+1) × Fin n

def read (g : Gauge) {b n : ℕ} (i : Page b n) : Tube →ₗ[ℂ] ℂ :=
  g.probe i.1 i.2

lemma slots_ball (g : Gauge) (d m b n : ℕ) :
    ∃ s : Finset (Page b n), s.card ≤ g.seats d m ∧
      ∀ x ∈ g.budget d, (∀ i ∈ s, g.read i x ∈ g.ball (m+1)) →
        ∀ i : Page b n, g.read i x ∈ g.ball (m+1) := by
  let V := g.span (g.C * (d+m))
  let L (i : Page b n) := (g.read i).comp V.subtype
  obtain ⟨s,hs,k⟩ := (g.span_thin _).sample L (g.ball (m+1)) (by
    rintro x ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun a => g.v (L a x))
      ⟨i,Finset.mem_univ i⟩
    have pos : 0 < g.v (L j x) := (g.v.pos hi).trans_le (hj i (Finset.mem_univ i))
    refine ⟨j, fun h => pos.ne' (by rw [h,map_zero]), fun a c hc => ?_⟩
    rw [mem_ball,map_mul,map_div₀,div_mul_eq_mul_div,div_le_iff₀ pos]
    exact mul_le_mul (mem_ball.mp hc) (hj a (Finset.mem_univ a)) (g.v.nonneg _) radius_nonneg)
  refine ⟨s,hs,fun x hx h i => ?_⟩
  obtain ⟨y,hy,e⟩ := hx.2 m
  have err (a : Page b n) : g.read a (x-y) ∈ g.ball (m+1) := e _ _
  have u : g.read i y ∈ g.ball (m+1) := by
    refine k ⟨y,hy⟩ (fun a ha => ?_) i
    simpa only [map_sub, sub_sub_cancel] using! sub_mem (h a ha) (err a)
  simpa using add_mem (err i) u

variable {d m b n : ℕ} {α : Type}

lemma collide [Fintype α] (obj : α → Tube) (val : α → Page b n → ℤ)
    (budgeted : ∀ a, obj a ∈ g.budget d)
    (reads : ∀ a i, g.read i (obj a) = ↑(val a i))
    (small : ∀ a i, |val a i| < 2^m)
    (many : 2^((m+1)*g.seats d m) < Fintype.card α) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ ∀ i, val a₁ i = val a₂ i := by
  obtain ⟨s,hs,k⟩ := g.slots_ball d m b n
  have inject (z : ℤ) (hz : |z| < 2^m) : ∃ i : Fin (2^(m+1)), (i.val:ℤ) = z + 2^m := by
    rw [abs_lt] at hz
    exact ⟨⟨(z+2^m).toNat, by
      rw [Int.toNat_lt (by omega), Nat.cast_pow, Nat.cast_ofNat, pow_succ]; omega⟩, by simp; omega⟩
  choose encode enc using inject
  let f (a : α) (i : s) := encode _ (small a i)
  have ni : ¬Function.Injective f := by
    intro h
    have := Fintype.card_le_of_injective _ h
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul] at this
    exact many.not_ge (this.trans (by gcongr))
  obtain ⟨a,c,e,ne⟩ := Function.not_injective_iff.mp ni
  refine ⟨a,c,ne,fun i => ?_⟩
  have h := k _ (sub_mem (budgeted a) (budgeted c)) (fun j hj => by
    have eq : val a j = val c j := by
      have ec := congrArg (fun t => (Fin.val t : ℤ)) (congrFun e ⟨j,hj⟩)
      simpa [f,enc] using ec
    rw [map_sub,reads,reads,eq,sub_self]
    exact zero_mem _) i
  rw [map_sub, reads, reads, ← Int.cast_sub] at h
  exact sub_eq_zero.mp (rigid h ((abs_sub ..).trans_lt ((add_lt_add (small a i) (small c i)).trans_eq
    (by rw [pow_succ,mul_two]))))

open Polynomial in
lemma isolate (g : Gauge) (s : Finset α) (wt : α → ℕ) (hwt : ∀ x ∈ s, wt x ≤ d) (a : α → ℤ)
    (h : ∀ i : Fin (d+1), ∑ x ∈ s, a x * (g.u i : ℤ)^(wt x) = 0) (w : ℕ) :
    ∑ x ∈ s with wt x = w, a x = 0 := by
  let P : ℤ[X] := ∑ x ∈ s, Polynomial.monomial (wt x) (a x)
  have deg : P.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun x hx => (natDegree_monomial_le ..).trans (hwt x hx)
  have inj : Function.Injective (fun i : Fin (d+1) => (g.u i : ℤ)) :=
    fun _ _ e => Fin.ext (Nat.eq_of_mul_eq_mul_left g.hD
      (Nat.add_left_cancel (Nat.cast_injective e : g.u _ = g.u _)))
  have eq := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj
    (fun i => by simpa [P,eval_finsetSum] using h i)
    (by simpa using deg)
  rw [Finset.sum_filter]
  simpa [P,finsetSum_coeff,Polynomial.coeff_monomial] using
    congrArg (fun Q : ℤ[X] => Q.coeff w) eq

lemma sparse_relation (g : Gauge) (s : Finset α) (wt : α → ℕ) (f : α → ZSer)
    (price : ∀ x ∈ s, g.Price (wt x) (f x) d) (k : ℕ)
    (small : s.card * (2^k * (n+2)^d * g.u d ^ d) < 2^m)
    (many : (m+1)*g.seats d m < k*s.card) :
    ∃ (a : α → ℤ), (∀ x ∈ s, |a x| ≤ 2^k) ∧ (∃ x ∈ s, a x ≠ 0) ∧
      ∀ w j, j < n → ∑ x ∈ s with wt x = w, a x * coeff j (f x) = 0 := by
  classical
  let A := s → Fin (2^k)
  let z (a : A) (x : α) : ℤ := if hx : x ∈ s then ↑(a ⟨x,hx⟩).val else 0
  have bounds (a : A) (x : α) (hx : x ∈ s) : 0 ≤ z a x ∧ z a x ≤ 2^k := by
    unfold z; rw [dite_eq_left hx]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (a ⟨x,hx⟩).isLt.le⟩
  let obj a := ∑ x ∈ s, (z a x) • g.wrap (wt x) (f x)
  let val a (i : Page d n) :=
    ∑ x ∈ s, z a x * coeff i.2 (f x) * (g.u i.1 : ℤ) ^ wt x
  have bud a : obj a ∈ g.budget d :=
    sum_mem fun x hx => (g.budget d).zsmul_mem (price x hx).mem _
  have reads a i : g.read i (obj a) = ↑(val a i) := by
    unfold val read obj
    rw [map_sum,Int.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_zsmul,zsmul_eq_mul,probe_wrap]
    push_cast
    ring
  have little a i : |val a i| < 2^m := by
    let U : ℤ := 2^k * ((n:ℤ)+2)^d * (g.u d : ℤ)^d
    refine (Finset.abs_sum_le_sum_abs ..).trans_lt
      ((Finset.sum_le_card_nsmul _ _ U ?_).trans_lt ?_)
    · intro x hx
      unfold U
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      refine mul_le_mul (mul_le_mul ?_ ((price x hx).growth i.2 |>.trans ?_) (abs_nonneg _) (by positivity))
        ?_ (by positivity) (by positivity)
      · rw [abs_of_nonneg (bounds a x hx).1]; exact (bounds a x hx).2
      · gcongr; exact i.2.isLt.le
      · unfold u
        have one : (1:ℤ) ≤ ↑(g.u d) := by unfold u; omega
        exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (g.u d : ℤ) by unfold u; gcongr; omega)
          _).trans (pow_le_pow_right₀ one (price x hx).le)
    · rw [nsmul_eq_mul]
      unfold U
      exact_mod_cast small
  obtain ⟨a,c,ne,e⟩ := collide obj val bud reads little (by
    unfold A
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide) many)
  refine ⟨fun x => z a x - z c x, ?_, ?_, fun w j hj => ?_⟩
  · intro x hx; dsimp only; rw [abs_le]; have := bounds a x hx; have := bounds c x hx; omega
  · by_contra! h
    apply ne
    funext x
    apply Fin.ext
    simpa [z] using sub_eq_zero.mp (h x x.property)
  · refine isolate g s wt (fun x hx => (price x hx).le)
      (fun x => (z a x - z c x)* coeff j (f x)) (fun i => ?_) w
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (e (i,⟨j,hj⟩))

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi

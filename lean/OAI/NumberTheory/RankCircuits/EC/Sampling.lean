module
public import OAI.NumberTheory.RankCircuits.EC.Weight
public import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Maximum-modulus bounds by sampling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

section

variable {ι : Type*} [Fintype ι] {L : ℝ}

lemma avoidance (X : ι → Pt) (hL : 1 ≤ L)
    (sep : ∀ i j, i ≠ j → 1 ≤ E.rho w (X i - X j) * L)
    {κ : Type*} [Fintype κ] (P : κ → Pt) (n : Fintype.card κ < Fintype.card ι) :
    ∃ i, ∀ k, 1 ≤ E.delta w (X i - P k) * (E.slack w ^ 2 * L) := by
  by_contra! h
  choose k hk using h
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k n
  have hi := hk i; rw [eq] at hi
  have s := sep i j ne
  rw [show X i - X j = (X i - P (k j)) - (X j - P (k j)) by abel] at s
  mist only [s,hi,hk j,hL]

variable {d : ℤ} {z : Z} {f : Z → ℂ}

lemma sample_bound (X : ι → Z) (hL : 1 ≤ L)
    (sep : ∀ i j, i ≠ j → 1 ≤ E.rho w (pr (X i) - pr (X j)) * L)

    (hf : E.T.Sec d z f) (hd : d.toNat < Fintype.card ι)
    {R} (h : ∀ i, w.v (f (X i)) / E.weight w d z (X i) ≤ R) (x) :
    let B := R * (E.slack w ^ 3 * L)^d.toNat
    w.v (f x) / E.weight w d z x ≤ B ∧
      ∀ y, f y = 0 → w.v (f x) / E.weight w d z x ≤ B * E.rho w (pr x - pr y) := by
  obtain ⟨P,c,hc,e⟩ := E.cost_bound_factor w hf
  obtain ⟨i,hi⟩ := E.avoidance w _ hL sep P (by simpa)
  let M := E.slack w ^ 3 * L
  let fct u k := E.delta w (pr u - P k)
  let H k := fct (X i) k * M
  have m : 0 ≤ M := by mist only [hL]
  have upper : c * ∏ k, H k ≤ R * M^d.toNat := by
    have h' := h i; rw [e] at h'
    simpa [H,fct,Finset.prod_mul_distrib,←mul_assoc] using
      mul_le_mul_of_nonneg_right h' (pow_nonneg m d.toNat)
  have low (k) : E.slack w ≤ H k := by
    have a := hi k
    unfold H fct; mist only [a]
  have prod (s : Finset (Fin d.toNat)) : (∏ k ∈ s, fct x k) ≤ ∏ k ∈ s, H k :=
    Finset.prod_le_prod₀ (fun _ _ ↦ E.delta_nonneg ..) (fun k _ ↦ (E.delta_le ..).trans (low k))

  dsimp only
  rw [e]
  refine ⟨(mul_le_mul_of_nonneg_left (prod _) hc).trans upper,fun y hy ↦
    le_trans ?_ (mul_le_mul_of_nonneg_right upper (E.rho_nonneg ..))⟩
  rcases eq_or_ne c 0 with rfl|ne
  · simp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have y0 := e y
  rw [hy,map_zero,zero_div] at y0
  obtain ⟨k,mem,hk⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp y0.symm).resolve_left ne)
  have eq := sub_eq_zero.mp ((E.delta_eq_zero ..).mp hk)
  rw [eq, ← Finset.mul_prod_erase _ _ mem,← Finset.mul_prod_erase _ H mem,
    mul_right_comm (H k)]
  exact mul_le_mul ((E.delta_compare ..).1.trans
      (mul_le_mul_of_nonneg_right (low k) (E.rho_nonneg ..))) (prod _)
    (Finset.prod_nonneg fun _ _ ↦ E.delta_nonneg ..) (by mist -zeta only [low k])

end

variable {d : ℤ} {z : Z} {f : Z → ℂ}

lemma grid_sep [Mist.Ultra w.v] {n : ℕ} (hn : w.v (n:ℂ) = 1)
    (i j : Grid n) (ne : i ≠ j) :
    E.rho w ((i:Pt) - j) = 1 :=
  E.rho_grid_unit w hn ((grid n).sub_mem i.property j.property)
    (sub_ne_zero.mpr (mt Subtype.ext ne))

lemma grid_max [Mist.Ultra w.v] (good : E.slack w = 1)
    {n : ℕ} (hn : w.v (n:ℂ) = 1)
    (hf : E.T.Sec d z f) (hd : d < (n^2 : ℕ))
    {R} (h : ∀ i : Grid n, w.v (f i.up) ≤ R) (x) :
    w.v (f x) / E.weight w d z x ≤ R := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have b := E.sample_bound w (fun i : Grid n ↦ i.up) le_rfl
    (fun i j ne ↦ by simp [E.grid_sep w hn i j ne])
    hf (by rw [Grid.card]; have : 0 < n^2 := pow_pos (NeZero.pos _) _; omega) (R := R)
    (fun i ↦ by
      rw [E.weight_tors,div_one]
      · exact h i
      · rw [Grid.pr_up]; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨n,NeZero.pos _,i.property⟩)
    x
  simpa [good] using b.1

lemma packing (n : ℕ) :
    ∃ k : ℕ, n < k^2 ∧ ∀ i j : Grid k, i ≠ j →
      1 ≤ E.rho w ((i:Pt)-j) * w.loss (n+1) := by
  cases w with
  | inf g =>
    refine ⟨n+1, by nlinarith, fun i j ne ↦ ?_⟩
    rw [World.loss_inf,mul_comm,←Nat.cast_add_one]
    exact E.rho_grid _ (Nat.succ_pos _) ((grid _).sub_mem i.property j.property)
      (sub_ne_zero.mpr (mt Subtype.ext ne))
  | @fin p e =>
    obtain ⟨q,l,qpr⟩ := Nat.exists_infinite_primes (max (n+1) (p.val+1))
    have unit := (World.v_nat_unit e q).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))
    refine ⟨q,lt_of_lt_of_le (show n < q by omega) (by nlinarith),fun i j ne ↦ ?_⟩
    rw [E.grid_sep _ unit i j ne]; simp

lemma avoid_points {ι : Type*} [Fintype ι] (P : ι → Pt) :
    ∃ Q, ∀ i, 1 ≤ E.delta w (Q-P i) * (E.slack w ^ 2 * w.loss (Fintype.card ι + 1)) := by
  obtain ⟨k,l,h⟩ := E.packing w (Fintype.card ι)
  have : NeZero k := ⟨by rintro rfl; simp at l⟩
  obtain ⟨i,b⟩ := E.avoidance w _ (by mist only) h P (by rw [Grid.card]; exact l)
  exact ⟨_,b⟩

lemma vanish_bound (hf : E.T.Sec d z f) {R} (h : ∀ x, w.v (f x) / E.weight w d z x ≤ R)
    {y} (hy : f y = 0) (x) :
    w.v (f x) / E.weight w d z x ≤
      R * (E.slack w ^ 3 * w.loss (d.toNat + 1)) ^ d.toNat * E.rho w (pr x - pr y) := by
  obtain ⟨k,l,s⟩ := E.packing w d.toNat
  have : NeZero k := ⟨by rintro rfl; simp at l⟩
  simp_rw [← Grid.pr_up] at s
  exact (E.sample_bound w _ (by mist only) s hf (by rw [Grid.card]; exact l)
    (fun _ ↦ h _) x).2 y hy

/-! ## Unit fill at standard places -/

section

variable [Mist.Ultra w.v] (good : E.slack w = 1)
include good

lemma pair_unit {ι : Type*} [Fintype ι] (P : ι → Pt) (z : Z) :
    ∃ a b, a+b=z ∧ E.delta w (pr a) = 1 ∧ E.delta w (pr b) = 1 ∧
      ∀ i, E.delta w (P i + pr a) = 1 ∧ E.delta w (P i + pr b) = 1 := by
  let P' : Option ι → Pt := (Option.elim · 0 P)
  let S : Option ι ⊕ Option ι → Pt := Sum.elim (fun i ↦ -P' i) (fun i ↦ P' i + pr z)
  obtain ⟨Q,h⟩ := E.avoid_points w S
  obtain ⟨a,rfl⟩ := pr_surjective Q

  have u i : E.delta w (pr a - S i) = 1 := by mist only [good,h i]
  have v (i : Option ι) :
      E.delta w (P' i + pr a) = 1 ∧ E.delta w (P' i + pr (z-a)) = 1 := by
    rw [add_comm,← sub_neg_eq_add,map_sub,←add_sub_assoc]
    exact ⟨u (.inl i),by rw [←delta_neg,neg_sub]; exact u (.inr i)⟩
  obtain ⟨da,db⟩ := v none
  exact ⟨a,z-a,by abel,by simpa [P'] using da,by simpa [P'] using db,fun i ↦ v (some i)⟩

end

structure Flat (d : ℤ) (z : Z) (f : Z → ℂ) : Prop where
  sec : E.T.Sec d z f
  bound : ∀ x, w.v (f x) / E.weight w d z x ≤ 1

def Fills {ι : Type*} (X : ι → Z) (d : ℤ) (z : Z) : Prop :=
  ∃ f, E.Flat w d z f ∧ ∀ i, w.v (f (X i)) / E.weight w d z (X i) = 1

lemma fills_add {ι : Type*} (X : ι → Z) {d' z'}
    (h : E.Fills w X d z) (h' : E.Fills w X d' z') : E.Fills w X (d+d') (z+z') := by
  obtain ⟨f,h,a⟩ := h
  obtain ⟨g,k,b⟩ := h'

  exact ⟨_,⟨h.sec.mul k.sec,fun x ↦ by mist only [h.bound x,k.bound x,E.weight_add w d d' z z' x]⟩,
    fun i ↦ by mist only [a i,b i,E.weight_add w d d' z z' (X i)]⟩

lemma fills [Mist.Ultra w.v] (good : E.slack w = 1)
    {ι : Type*} [Fintype ι] (X : ι → Z) (hd : 2 ≤ d) : E.Fills w X d z := by
  have single (a) (s : E.delta w (pr a) = 1)
      (t : ∀ i, E.delta w (pr (X i) + pr a) = 1) : E.Fills w X 1 a := by
    have na : pr a ≠ 0 := by mist only [s,E.delta_eq_zero w (pr a)]
    exact ⟨_,⟨(E.T.sec_psi a).div_const (E.T.sigma a),
      fun x ↦ by rw [E.cost_psi_ratio w na]; mist only [good,s]⟩,
      fun i ↦ by rw [E.cost_psi_ratio w na, t i,s,div_one]⟩
  induction d,hd using Int.leInduction generalizing z with
  | base =>
    obtain ⟨a,b,rfl,da,db,p⟩ := E.pair_unit w good (fun i ↦ pr (X i)) z
    exact E.fills_add w X (single a da (fun i ↦ (p i).1)) (single b db (fun i ↦ (p i).2))
  | succ d hd ih =>
    obtain ⟨a,b,rfl,-,db,p⟩ := E.pair_unit w good (fun i ↦ pr (X i)) z
    exact E.fills_add w X ih (single b db (fun i ↦ (p i).2))

end OAI.NumberTheory.RankCircuits.EC.Geo

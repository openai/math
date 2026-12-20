module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Gap
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Coat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

abbrev pi : P.T := p.val

lemma q_ne : P.q ≠ 0 := (lt_trans zero_lt_one P.q_gt).ne'

lemma baseBi : Bi (p.val : P.R) P.u :=
  bi_prime P.p_prime (.of_ne_zero P.p_prime.ne_zero) (.of_ne_zero P.u_prime.ne_zero)
    P.p_ndvd

lemma baseMult : mult (p.val : P.R) P.u = P.q := by
  rw [mult, rix_top, box, ← P.maximal]
  rfl

lemma ofL_regular {x : P.R} (h : IsRegular x) : IsRegular (Over.ofL K x) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro a b e
  dsimp only at e
  refine Over.ext (RingOfIntegers.basis K) fun i => h.left ?_
  dsimp only
  rw [← Over.coord_ofL_mul, ← Over.coord_ofL_mul, e]

lemma ofL_bi {x y : P.R} (h : Bi x y) : Bi (Over.ofL K x) (Over.ofL K y) := by
  refine ⟨P.ofL_regular h.left, P.ofL_regular h.right, ?_⟩
  intro z
  simp only [Over.ofL_dvd (RingOfIntegers.basis K), Over.coord_ofL_mul]
  exact fun H i => h.cancel (H i)

lemma axes : Bi P.pi P.U := by
  simpa only [map_natCast] using P.ofL_bi P.baseBi

lemma beta_pi (i) : Bi (P.β i) P.pi :=
  bi_prime (P.beta_prime i) (P.beta_reg i) P.axes.left (P.p_not i)

lemma beta_U (i) : Bi (P.β i) P.U :=
  bi_prime (P.beta_prime i) (P.beta_reg i) P.axes.right (P.U_not i)

lemma beta_beta {i k} (ne : i ≠ k) : Bi (P.β i) (P.β k) :=
  bi_prime (P.beta_prime i) (P.beta_reg i) (P.beta_reg k) (P.beta_ndvd ne)


abbrev X (j : Shift J) := Over.ofL K (P.Xi j)

lemma X_prod (j : Shift J) : P.X j = ∏ σ, P.β (j,σ) := (P.prod_beta j).symm

lemma X_eq (j : Shift J) : ∃ a b : P.T, IsUnit a ∧ IsUnit b ∧
    P.X j = P.pi*a - P.U^(P.e j)*b := by
  obtain ⟨a,b,ua,ub,h⟩ := P.Xi_eq j
  exact ⟨_,_,ua.map (Over.ofL K), ub.map (Over.ofL K), by
    rw [X,h,map_sub,map_mul,map_mul,map_pow,map_natCast]⟩

lemma beta_dvd_X (i) : P.β i ∣ P.X i.1 := by
  rw [P.X_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)

lemma box_switch {j x} (h : x ∣ P.X j) :
    box x P.pi = box x (P.U^(P.e j)) := by
  obtain ⟨a,b,ua,ub,e⟩ := P.X_eq j
  exact box_eq ua ub (e ▸ h)

lemma box_beta {i k} (ne : i ≠ k) :
    box (P.β i) (P.β k) = box (P.β i) (P.U^(P.c i k)) := by
  obtain ⟨a,ua,h⟩ := P.c_eq ne
  exact box_eq isUnit_one (ua.map (Over.ofL K)) (by rwa [mul_one])

lemma mult_beta_U (i) : mult (P.β i) P.U = P.q := by
  rw [mult, rix_top]
  exact P.beta_card i

lemma mult_beta_pi (i) : mult (P.β i) P.pi = P.q^(P.e i.1) := by
  rw [mult, P.box_switch (P.beta_dvd_X i), ← mult, (P.beta_U i).mult_pow, P.mult_beta_U]

lemma mult_beta_beta {i k} (ne : i ≠ k) :
    mult (P.β i) (P.β k) = P.q^(P.c i k) := by
  rw [mult, P.box_beta ne, ← mult, (P.beta_U i).mult_pow, P.mult_beta_U]


lemma X_reg (j) : IsRegular (P.X j) := by
  rw [P.X_prod]; exact IsRegular.prod (fun _ _ => P.beta_reg _)

lemma X_pi (j) : Bi (P.X j) P.pi := by
  rw [P.X_prod]; exact (bi_prod P.axes.left (fun _ _ => (P.beta_pi _).symm)).symm

lemma X_U (j) : Bi (P.X j) P.U := by
  rw [P.X_prod]; exact (bi_prod P.axes.right (fun _ _ => (P.beta_U _).symm)).symm

lemma beta_X {i j} (ne : i.1 ≠ j) : Bi (P.β i) (P.X j) := by
  rw [P.X_prod]
  exact bi_prod (P.beta_reg _) (fun _ _ => P.beta_beta (fun h => ne (congrArg Prod.fst h)))

lemma X_X {j k} (ne : j ≠ k) : Bi (P.X j) (P.X k) := by
  rw [P.X_prod]; exact (bi_prod (P.X_reg k) (fun _ _ => (P.beta_X ne).symm)).symm

variable [IsGalois ℚ K]

lemma mult_X_U (j) : mult (P.X j) P.U = P.q ^ Module.finrank ℚ K := by
  rw [mult_comm,P.X_prod,mult_prod (fun _ _ => (P.beta_U _).symm)]
  simp_rw [mult_comm P.U, P.mult_beta_U]
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

lemma mult_X_pi (j) : mult (P.X j) P.pi = P.q ^ (Module.finrank ℚ K * P.e j) := by
  rw [mult, P.box_switch (dvd_refl (P.X j)), ← mult, (P.X_U j).mult_pow, P.mult_X_U, pow_mul]

end OAI.NumberTheory.RankCircuits.WPrism

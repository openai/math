module
public import OAI.NumberTheory.RankCircuits.Glaze.Ruler
public import OAI.NumberTheory.RankCircuits.Glaze.Bins
public import OAI.NumberTheory.RankCircuits.EC.Localize
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real EC Classical

private lemma census (N m d : ℕ) (np : 100 ≤ N) (big : N^4*N^4 ≤ m) (dd : d ≤ 4) :
    2*m*((m/(N^4*N^4)+2)*(2*(N*N^4)+1)) * N^3 +
      ((m/N^4+1)^2 * (4*N^2*d))*N^3 ≤ 100*m^2 := by
  have nh : 1 ≤ N := by omega
  have n4 : 1 ≤ N^4 := one_le_pow₀ nh
  have n5 : 1 ≤ N*N^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have u : N^4 ≤ m := le_trans (Nat.le_mul_of_pos_right _ n4) big
  have qa : (m/N^4+1)*N^4 ≤ 2*m := by rw [add_mul]; linarith [Nat.div_mul_le_self m (N^4)]
  have qb : (m/(N^4*N^4)+2)*(N^4*N^4) ≤ 3*m := by rw [add_mul]; linarith [Nat.div_mul_le_self m (N^4*N^4)]
  rw [show 100*m^2 = 18*m^2+82*m^2 by ring]
  apply Nat.add_le_add
  · calc
      _ ≤ 2*m*((m/(N^4*N^4)+2)*(3*(N*N^4)))*N^3 := by gcongr; omega
      _ = 6*m*((m/(N^4*N^4)+2)*(N^4*N^4)) := by ring
      _ ≤ 6*m*(3*m) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ ((m/N^4+1)^2 * (4*N^2*4))*N^6 := by gcongr; decide
      _ = 16*((m/N^4+1)*N^4)^2 := by ring
      _ ≤ 16*(2*m)^2 := by gcongr
      _ ≤ _ := by nlinarith

variable {m : ℕ} [NeZero m]

/-- Torsion transported along point-group automorphism. -/
def drift (p : Pt ≃+ Pt) : Grid m ≃+ Grid m :=
  { p.toEquiv.subtypeEquiv (fun x => by
      change x ∈ grid m ↔ p x ∈ grid m
      rw [mem_grid,mem_grid,← map_nsmul]
      exact (map_eq_zero_iff _ p.injective).symm)
    with map_add' := fun x y => Subtype.ext (p.map_add _ _) }

/-- Spectral frequency rotation. -/
def square (N : ℕ) (p : Pt ≃+ Pt) (x : Grid m) : ℕ × ℕ :=
  face (bin (N^4) (drift p).toEquiv x)

lemma square_span {N : ℕ} (np : 0 < N) {p : Pt ≃+ Pt} {x y : Grid m}
    (e : square N p x = square N p y) :
    m * dist (p y) (p x) ≤ (N:ℝ)^8 := by
  have h := span_face (N^4) (drift p).toEquiv (by positivity) e
  push_cast at h; exact h.trans (by apply le_of_eq; ring)

private lemma square_small (N : ℕ) (p : Pt ≃+ Pt) (x : Grid m)
    (h : m ≤ N^4*N^4) : square N p x = (0,0) := by
  have z (a : ZMod m) : a.val / (N^4*N^4) = 0 :=
    Nat.div_eq_of_lt (a.val_lt.trans_le h)
  simp [square,z]

section

variable (E : Geo) (g : ℂ ≃+* ℂ) {N d : ℕ} {f : Grid m → ℂ}
    {A : Matrix (Grid m) (Grid m) ℂ}

/-- Obtain row-bin approximants. -/
private lemma bin_approximant (np : 100 ≤ N) (gap : 2*(E.Cgeo:ℝ)^3 < N)
    (loc : E.T.Localizes d f) (c : ℂ)
    (kernel : ∀ i j, A i j = c * g (fourier f (i-j)))
    (b : Bin m (N^4)) (t : ℕ) :
    let s := (drift (m := m) (E.auto g)).toEquiv
    ∃ u v : Fin t × Fin d → Grid m → ℂ, ∀ i j,
      bin (N^4) s i = b → i ∉ rim (N^4) s (N*N^4) →
      face b ≠ square N (E.auto g) j →
      ‖A i j - ∑ a, u a i * v a j‖ ≤ (1/2)^t * ‖A i j‖ := by
  intro s
  by_cases good : ∃ x, bin (N^4) s x = b ∧ x ∉ rim (N^4) s (N*N^4)
  swap
  · exact ⟨0,0, fun i _ e w => (good ⟨i,e,w⟩).elim⟩
  obtain ⟨x,rfl,w⟩ := good
  obtain ⟨u,v,h⟩ := E.localize g loc (E.auto g x) t c
  refine ⟨u,v,fun i j e _ diff => ?_⟩
  rw [kernel]; apply h
  have n4 : 0 < N^4 := by positivity
  have hi : m * dist (E.auto g i) (E.auto g x) ≤ ((N^4:ℕ):ℝ) :=
    span_bin _ s n4 e.symm
  have hj : ((N*(N^4):ℕ):ℝ) < m * dist (E.auto g j) (E.auto g x) :=
    lt_of_not_ge fun h => diff (rim_near _ s n4 w h)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_left_comm (m : ℝ)]
  apply lt_of_le_of_lt _ hj
  rw [Nat.cast_mul]
  exact mul_le_mul gap.le hi (by positivity) (by positivity)

private lemma attenuation (n : ℕ) :
    (1/2:ℝ) ^ (4*n) ≤ exp (-(n:ℝ)*2) := by
  rw [pow_mul,show -(n:ℝ)*2=n*(-2:ℝ) by ring,exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [exp_neg, le_inv_comm₀ (by positivity) (exp_pos _)]
  rw [show (2:ℝ)=1+1 by norm_num, exp_add]
  have h := mul_self_le_mul_self (exp_pos 1).le exp_one_lt_d9.le
  linarith

/-- Fourier power localized on close-key squares. -/
lemma diffraction [DecidableEq (Grid m)] (np : 100 ≤ N) (gap : 2*(E.Cgeo:ℝ)^3 < N)
    (loc : E.T.Localizes d f) (dlo : d ≤ 4) (c : ℂ)
    (kernel : ∀ i j, A i j = c * g (fourier f (i-j)))
    {u : ℝ} (up : 1 ≤ u) (bd : Guard u A) (size : (m:ℝ)^2 ≤ exp u)
    (k : ℕ) (klo : k ≤ N) (tiny : 4*(k+1)*u ≤ (N:ℝ)^2) :
    Lantern (20*(k+1)*u) (1/(N:ℝ)) (-((N:ℝ)^2)/4)
      (fun i j => square N (E.auto g) i = square N (E.auto g) j) (A^k) := by
  have np' : 100 ≤ (N:ℝ) := by exact_mod_cast np
  have n0 : 0 < (N:ℝ) := by linarith
  have dim : (Nat.card (Grid m) : ℝ) ≤ exp u := by
    rw [Nat.card_eq_fintype_card,Grid.card,Nat.cast_pow]; exact size
  have kk : 0 ≤ (k:ℝ) := by positivity
  have ku : k ≤ k*u := le_mul_of_one_le_right kk up
  rcases le_total m (N^4*N^4) with small|big
  · have b : Guard (20*(k+1)*u) (A^k) := (bd.pow k).mono (by linarith)
    refine ⟨b,A^k,0,0,∅,b,Guard.zero,Guard.zero,?_,by simp,by simp; positivity,?_⟩
    · intro i j ne
      exact (ne (by dsimp; rw [square_small _ _ _ small,square_small _ _ _ small])).elim
    simp [(exp_pos _).le]
  let s := (drift (m := m) (E.auto g)).toEquiv
  obtain ⟨B,R,w,supp,noise,rank⟩ := bin_rank (bin (N^4) s) face
    (rim (N^4) s (N*N^4)) A (ε := -((N:ℝ)^2))
    (D := Fin (4*N^2) × Fin d) (by
      intro b
      obtain ⟨u',v',h⟩ := bin_approximant E g np gap loc c kernel b (4*N^2)
      refine ⟨u',v',fun i j e ok diff => (h _ _ e ok diff).trans ?_⟩
      refine (mul_le_mul (attenuation _) (bd.entry i j) (norm_nonneg _) (exp_pos _).le).trans ?_
      rw [← exp_add,Nat.cast_pow]
      exact exp_le_exp.mpr (by linarith))
  have rr : R.rank * N^3 ≤ 100 * Nat.card (Grid m) := by
    rw [Nat.card_eq_fintype_card, Grid.card]
    refine (Nat.mul_le_mul_right _ (rank.trans (Nat.add_le_add_right (rim_count _ s _) _))).trans ?_
    rw [add_mul]
    simpa [Bin,Nat.card_eq_fintype_card, pow_two] using census N m d np big dlo
  have rr' : (R.rank:ℝ) ≤ (100/(N:ℝ)^3)*Nat.card (Grid m) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast rr
  refine (lantern_pow (square N (E.auto g)) up dim bd (bd.mask w) noise
    (by simp) supp rr' k).mono le_rfl ?_ (by linarith)
  field_simp
  have kn : (k:ℝ) ≤ N := by exact_mod_cast klo
  nlinarith

end
end OAI.NumberTheory.RankCircuits.Glaze

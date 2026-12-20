module

public import OAI.NumberTheory.ShaFiniteness.Op.Basic
public import OAI.NumberTheory.RankCircuits.Pas.Cabin

/-!
# Spectator port actions

A port is a Cartesian factor of the spectator set presented as a get/put lens.
Matrix inflation on such a factor preserves cost and relative rank exactly, and
intertwines pure matrix actions on any orthogonal port.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.RankCircuits.Pas

variable {S A B C : Obj.{0}} {x : HP S A} {y : HP S B}

lemma hpOrth.inside (h : hpOrth x y) (z : HP C S) : hpOrth (hpSub z x) (hpSub z y) := by
  standardize with h; exact h.inside _

lemma hpOrth.pair {z : HP S C} (hx : hpOrth z x) (hy : hpOrth z y) (h : hpOrth x y) :
    hpOrth z (hpPair x y h) := by
  standardize with h hx hy; exact hx.pair hy _

lemma hpFst_orth_snd : hpOrth (S := A ×ᵢ B) hpFst hpSnd := by
  standardize; exact Port.fst_orth_snd

@[simp] lemma hpPair_fst (h : hpOrth x y) : hpSub (hpPair x y h) hpFst = x := by
  standardize with h; exact x.pair_sub_fst ..

@[simp] lemma hpPair_snd (h : hpOrth x y) : hpSub (hpPair x y h) hpSnd = y := by
  standardize with h; exact x.pair_sub_snd ..

lemma hpSub_assoc (x : HP S A) (y : HP A B) (z : HP B C) :
    hpSub (hpSub x y) z = hpSub x (hpSub y z) := by standardize; rfl


@[internal] def hpInflate {R : Type*} [Zero R] (x : HP S A) (M : HMatrix A A R) :
    HMatrix S S R := ★(x.infM M)

end OAI.NumberTheory.RankCircuits.Pas

namespace OAI.NumberTheory.RankCircuits.Pas.Port

open Matrix

variable {S A K : Type*} (x : Port S A)

lemma card_get (p : A → Prop) :
    Nat.card {s // p (x.get s)} * Nat.card A = Nat.card {a // p a} * Nat.card S := by
  let e : {s // p (x.get s)} × A ≃ {a // p a} × S :=
    { toFun := fun (⟨s, hs⟩, a) => (⟨x.get s, hs⟩, x.put s a)
      invFun := fun (⟨a, ha⟩, s) => (⟨x.put s a, by simpa⟩, x.get s)
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; simp
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; simp }
  simpa only [Nat.card_prod] using Nat.card_congr e


open Matrix.TransvectionStruct in
lemma rank_infM [Field K] [Fintype S] [Fintype A] (M : Matrix A A K) :
    (x.infM M).rank * Nat.card A = M.rank * Nat.card S := by
  classical
  obtain ⟨l, r, d, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd (l : List (Matrix.TransvectionStruct A K)) :
      IsUnit (l.map toMatrix).prod.det := by simp
  have hd' (l : List (Matrix.TransvectionStruct A K)) :
      IsUnit (x.infM (l.map toMatrix).prod).det :=
    (isUnit_iff_isUnit_det _).mp (((isUnit_iff_isUnit_det _).mpr (hd l)).map x.infHom)
  rw [e, infM_mul, infM_mul, rank_mul_eq_left_of_isUnit_det _ _ (hd r),
    rank_mul_eq_left_of_isUnit_det _ _ (hd' r), rank_mul_eq_right_of_isUnit_det _ _ (hd l),
    rank_mul_eq_right_of_isUnit_det _ _ (hd' l),
    show x.infM (diagonal d) = diagonal (fun s => d (x.get s)) from x.vary_diagonal (fun _ => d),
    rank_diagonal, rank_diagonal]
  simpa only [Nat.card_eq_fintype_card] using x.card_get (d · ≠ 0)

lemma all_infM_iff [Zero K] [Nonempty S] (p : K → Prop) (hp : p 0) (M : Matrix A A K) :
    (∀ i j, p (x.infM M i j)) ↔ ∀ i j, p (M i j) := by
  constructor
  · intro h i j
    obtain ⟨s, rfl⟩ := x.surject i
    simpa only [infM, vary_put] using h s (x.put s j)
  · intro h i j
    classical
    simp only [infM, vary, of_apply]
    split
    · apply h
    · exact hp

end OAI.NumberTheory.RankCircuits.Pas.Port

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {S A B : Obj.{0}} {K G : Type} [Field K] {n : ℕˢ} (x : HP S A)

@[internal] def inflate (M : Op A K G) : Op S K G := ★(x.infM M)

lemma inflate_subport (y : HP A B) (M : Op B K G) :
    inflate (hpSub x y) M = inflate x (inflate y M) := by
  standardize
  apply Port.infM_subport

lemma rename_inflate {G' : Type} (f : G → G') (M : Op A K G) :
    rename f (inflate x M) = inflate x (rename f M) := by
  standardize
  symm
  exact x.vary_map (fun _ => M) _ (by simp)

section predicates
variable [hs : Nonempty S]

@[simp] lemma inflate_bdd (M : Op A K G) (c : ℝˢ) :
    (inflate x M).Bdd c ↔ M.Bdd c := by
  standardize with hs
  exact x.all_infM_iff (fun m => ∀ g (v : Arch K), ‖v (m.coeff g)‖ ≤ Real.exp c)
    (by simp [Real.exp_nonneg]) M

@[simp] lemma inflate_supported (M : Op A K G) (s : Set G) :
    (inflate x M).Supported s ↔ M.Supported s := by
  standardize with hs
  exact x.all_infM_iff (fun m => ∀ g, m.coeff g ≠ 0 → g ∈ s) (by simp) M

@[simp] lemma inflate_integral (M : Op A K G) :
    (inflate x M).Integral ↔ M.Integral := by
  standardize with hs
  exact x.all_infM_iff (fun m => ∀ g, IsIntegral ℤ (m.coeff g)) (by simp [isIntegral_zero]) M

@[simp] lemma inflate_integralAt {p : Nat.Primes} (v : FinEmb K p) (M : Op A K G) :
    (inflate x M).IntegralAt v ↔ M.IntegralAt v := by
  standardize with hs
  exact x.all_infM_iff (fun m => ∀ g, ‖v (m.coeff g)‖ ≤ 1) (by simp) M

@[simp] lemma logHouse_inflate (M : Op A K G) :
    (inflate x M).logHouse = M.logHouse := by
  have h : ∀ c, _ := inflate_bdd x M
  standardize with h
  simp_rw [h]

@[simp] lemma cost_inflate (M : Op A K G) :
    (inflate x M).cost n = M.cost n := by simp [cost]

@[simp] lemma inflate_finiteSupport (M : Op A K G) :
    (inflate x M).FiniteSupport ↔ M.FiniteSupport := by simp [FiniteSupport]

@[simp] lemma inflate_good (M : Op A K G) :
    (inflate x M).Good n ↔ M.Good n := by
  constructor <;> rintro ⟨a,b,c⟩ <;> constructor <;> simp_all

@[simp] lemma inflate_local {p : Nat.Primes} (v : FinEmb K p) (M : Op A K G) :
    (inflate x M).Local v ↔ M.Local v := by
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> simp_all

@[simp] lemma inflate_pure [Group G] (M : Op A K G) :
    (inflate x M).Pure ↔ M.Pure := inflate_supported ..

end predicates

variable [Group G]

lemma matrix_inflate (M : Op A K G) :
    (inflate x M).matrix = hpInflate x M.matrix := by
  standardize
  symm
  exact x.vary_map (fun _ => M) _ (by simp)


lemma inflate_ofMatrix (M : HMatrix A A K) :
    inflate x (ofMatrix M) = (ofMatrix (hpInflate x M) : Op S K G) := by
  standardize
  exact x.vary_map (fun _ => M) _ (by simp)

variable [HIdx S] [HIdx A]

@[simp] lemma inflate_mul (M N : Op A K G) :
    inflate x (M * N) = inflate x M * inflate x N := by
  standardize
  exact x.infM_mul ..

@[simp] lemma inflate_one : inflate x (1 : Op A K G) = 1 := by
  standardize
  exact x.vary_one

@[simp] lemma inflate_zero : inflate x (0 : Op A K G) = 0 := by
  standardize
  exact x.vary_zero

@[simp] lemma inflate_add (M N : Op A K G) :
    inflate x (M + N) = inflate x M + inflate x N := by
  standardize
  exact x.vary_add ..

def inflateHom : Op A K G →+* Op S K G where
  toFun := inflate x
  map_mul' := inflate_mul x
  map_one' := inflate_one x
  map_zero' := inflate_zero x
  map_add' := inflate_add x

@[simp] lemma inflateHom_apply (M : Op A K G) : inflateHom x M = inflate x M := rfl

@[simp] lemma inflate_sub (M N : Op A K G) :
    inflate x (M - N) = inflate x M - inflate x N := map_sub (inflateHom x) M N

lemma inflate_sum {ι : Type*} (s : Finset ι) (M : ι → Op A K G) :
    inflate x (∑ i ∈ s, M i) = ∑ i ∈ s, inflate x (M i) := map_sum (inflateHom x) M s

lemma inflate_isUnit {M : Op A K G} (h : IsUnit M) : IsUnit (inflate x M) := h.map (inflateHom x)

@[simp] lemma inflate_scalar (c : Hy K) : inflate x (scalar c) = (scalar c : Op S K G) := by
  standardize
  exact x.vary_diagonal _

@[simp] lemma inflate_gate (g : G) : inflate x (gate g) = (gate g : Op S K G) := by
  standardize
  exact x.vary_diagonal _

@[simp] lemma inflate_mask (p : IPred A) :
    inflate x (mask p) = (mask (icomp p (hpGet x)) : Op S K G) := by
  standardize
  exact x.vary_diagonal _

@[simp] lemma inflate_rat [Nonempty S] (M : Op A K G) :
    (inflate x M).Rat n ↔ M.Rat n := by
  unfold Rat
  simp_rw [← inflate_scalar x, ← inflate_mul, inflate_good]

lemma rawRank_inflate (M : Op A K G) :
    (inflate x M).rawRank * hcard A = M.rawRank * hcard S := by
  have h := matrix_inflate x M
  standardize with h
  rw [h]
  exact x.rank_infM _


@[simp] lemma rank_inflate [hs : Nonempty S] (M : Op A K G) :
    (inflate x M).rank = M.rank := by
  unfold rank
  congr 1
  have h := rawRank_inflate x M
  standardize with hs h
  have : Nonempty A := hs.map x.get
  have ha := Nat.card_pos (α := A)
  have hs := Nat.card_pos (α := S)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h

variable {x}

lemma Pure.commute_inflate [HIdx B] {M : Op A K G} (hM : M.Pure)
    {y : HP S B} (h : hpOrth x y) (N : Op B K G) :
    Commute (inflate x M) (inflate y N) := by
  show _ * _ = _ * _
  have fa : HFinite A := inferInstance
  have fb : HFinite B := inferInstance
  standardize with hM h fa fb
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  classical
  have he (i j) : M i j = MonoidAlgebra.single 1 ((M i j).coeff 1) := by
    ext g
    by_cases hg : g = 1
    · simp [hg]
    have hz : (M i j).coeff g = 0 := of_not_not fun h' => hg (hM i j g h')
    simp [hg, hz]
  refine h.slide _ _ _ _ ?_
  intro s a b
  rw [he]
  exact MonoidAlgebra.single_one_comm ..

end OAI.NumberTheory.ShaFiniteness.Op

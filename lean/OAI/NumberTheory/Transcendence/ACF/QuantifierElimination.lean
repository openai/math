module

public import OAI.NumberTheory.Transcendence.ACF.Core
public import OAI.NumberTheory.Transcendence.Eff.Determinism
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# Effective elimination in algebraically closed fields

We use elementary univariate elimination by pseudo-division after
branching on degree. No characteristic constraint.

Then we deduce the `Logic` node for symbolic descriptions over ACF.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ACF.QE
open Effective

noncomputable section

/-! ## The task of producing a DNF formula -/

abbrev Condition (I : Type) := (w : World) → (I → w.K) → Prop

def dnf (I : Type) [ERep I] (p : Condition I) : ETask :=
  FIND φ : Formula I, ∀ w v, holds φ v ↔ p w v

@[local effect] lemma dnf_holds :
    Can (ALL (I : Type) [ERep I], INPUT φ, dnf I (fun _ v => holds φ v)) := by
  eff_intro I _ φ
  eff_use φ
  · eff
  exact fun _ _ => Iff.rfl

lemma dnf_via :
    Can (ALL (I : Type) [ERep I] (p q : Condition I), dnf I p ⟶ₑ
      ALL (_ : ∀ w v, p w v ↔ q w v), dnf I q) := by
  eff_intro I _ p q _ h
  rw [← show p = q by funext w v; exact propext (h w v)]
  eff

open MvPolynomial in
@[local effect] lemma dnf_zero :
    Can (ALL (I : Type) [ERep I], INPUT f : MvPolynomial I ℤ,
      dnf I (fun _ v => aeval v f = 0)) := by
  eff_intro I _ f
  eff_use [([f], [])]
  · eff
  intro w v
  simp [holds]

open MvPolynomial in
lemma dnf_ne :
    Can (ALL (I : Type) [ERep I], INPUT f : MvPolynomial I ℤ,
      dnf I (fun _ v => aeval v f ≠ 0)) := by
  eff_intro I _ f
  eff_use [([], [f])]
  · eff
  intro w v
  simp [holds]

lemma dnf_static :
    Can (ALL (I : Type) [ERep I], INPUT p : Prop, dnf I (fun _ _ => p)) := by
  eff_intro I _ p
  eff_cases h : p
  · eff
  · eff_use [([], [])]
    · eff
    simp [holds, h]
  · eff_use []
    · eff
    simp [holds, h]

@[local effect] lemma dnf_or :
    Can (ALL (I : Type) [ERep I] (p q : Condition I),
      dnf I p ⟶ₑ dnf I q ⟶ₑ dnf I (fun w v => p w v ∨ q w v)) := by
  eff_intro I _ p q ep eq
  eff_obtain φ hφ := ep
  eff_obtain ψ hψ := eq
  eff_use φ ++ ψ
  · eff
  intro w v
  dsimp only
  rw [← hφ, ← hψ]
  simp [holds, or_and_right, exists_or]

@[local effect] lemma dnf_and :
    Can (ALL (I : Type) [ERep I] (p q : Condition I),
      dnf I p ⟶ₑ dnf I q ⟶ₑ dnf I (fun w v => p w v ∧ q w v)) := by
  eff_intro I _ p q ep eq
  eff_obtain φ hφ := ep
  eff_obtain ψ hψ := eq
  eff_use φ.flatMap fun c => ψ.map fun d => (c.1 ++ d.1, c.2 ++ d.2)
  · eff
  intro w v
  dsimp only
  rw [← hφ, ← hψ]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 he
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    rw [List.forall_mem_append] at h1 h2
    exact ⟨⟨c, hc, h1.1, h2.1⟩, ⟨d, hd', h1.2, h2.2⟩⟩
  · rintro ⟨⟨c, hc, hc1, hc2⟩, ⟨d, hd, hd1, hd2⟩⟩
    exact ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨d, hd, rfl⟩⟩,
      List.forall_mem_append.2 ⟨hc1, hd1⟩, List.forall_mem_append.2 ⟨hc2, hd2⟩⟩

@[local effect] lemma dnf_exists_list :
    Can (ALL (I : Type) [ERep I] (T : Type) [ERep T] (p : T → Condition I),
      INPUT l : List T, (INPUT x, ALL (_ : x ∈ l), dnf I (p x)) ⟶ₑ
        dnf I (fun w v => ∃ x ∈ l, p x w v)) := by
  eff_intro I _ T _ p
  eff_apply can_list_induction
  · eff_intro _
    eff_apply dnf_via I (fun _ _ => False)
    · simp
    eff [dnf_static]
  · eff_intro x l ih ep
    eff_apply dnf_via I (fun w v => p x w v ∨ ∃ y ∈ l, p y w v)
    · simp
    eff_apply dnf_or
    · eff_apply ep x List.mem_cons_self
      eff
    · eff_apply ih
      eff_intro y hy
      eff_apply ep y (List.mem_cons_of_mem _ hy)
      eff

@[local effect] lemma dnf_forall_list :
    Can (ALL (I : Type) [ERep I] (T : Type) [ERep T] (p : T → Condition I),
      INPUT l : List T, (INPUT x, ALL (_ : x ∈ l), dnf I (p x)) ⟶ₑ
        dnf I (fun w v => ∀ x ∈ l, p x w v)) := by
  eff_intro I _ T _ p
  eff_apply can_list_induction
  · eff_intro _
    eff_apply dnf_via I (fun _ _ => True)
    · simp
    eff [dnf_static]
  · eff_intro x l ih ep
    eff_apply dnf_via I (fun w v => p x w v ∧ ∀ y ∈ l, p y w v)
    · simp
    eff_apply dnf_and
    · eff_apply ep x List.mem_cons_self
      eff
    · eff_apply ih
      eff_intro y hy
      eff_apply ep y (List.mem_cons_of_mem _ hy)
      eff

open MvPolynomial in
@[local effect] lemma dnf_not :
    Can (ALL (I : Type) [ERep I] (p : Condition I),
      dnf I p ⟶ₑ dnf I (fun w v => ¬p w v)) := by
  eff_intro I _ p ep
  eff_obtain φ hφ := ep
  eff_apply dnf_via I (fun _ v => ∀ c ∈ φ,
    (∃ f ∈ c.1, aeval v f ≠ 0) ∨ (∃ f ∈ c.2, aeval v f = 0))
  · intro w v
    dsimp only
    rw [← hφ]
    simp [holds, or_iff_not_imp_left]
  eff [dnf_ne]

lemma dnf_pull :
    Can (ALL (I J : Type) [ERep I] [ERep J] (p : Condition I),
      decEqE I ⟶ₑ decEqE J ⟶ₑ dnf I p ⟶ₑ INPUT u : I → J, dnf J (fun w v => p w (v ∘ u))) := by
  eff_intro I J _ _ p _ _ ep u
  eff_obtain φ hφ := ep
  eff_use φ.map (fun c => (c.1.map (MvPolynomial.rename u), c.2.map (MvPolynomial.rename u)))
  · eff
  intro w v
  dsimp only
  rw [← hφ]
  simp [holds, MvPolynomial.aeval_rename]

/-! ## Pseudo-division -/

open Polynomial
variable {I : Type} {K : Type} [Field K]

abbrev Up (I : Type) := Polynomial (MvPolynomial I ℤ)

def atV (v : I → K) : Up I →+* Polynomial K :=
  mapRingHom (MvPolynomial.aeval v).toRingHom

lemma coeff_at (v : I → K) (f : Up I) (i : ℕ) :
    (atV v f).coeff i = MvPolynomial.aeval v (f.coeff i) :=
  coeff_map (MvPolynomial.aeval v).toRingHom i

def step {R : Type} [CommRing R] (f : Polynomial R) (d s : ℕ) (g : Polynomial R) :
    Polynomial R :=
  C (f.coeff d) * g - C (g.coeff (d+s)) * (f * X ^ s)

lemma step_at (v : I → K) (f g : Up I) (d s : ℕ) :
    atV v (step f d s g) = step (atV v f) d s (atV v g) := by
  simp [atV, step]

lemma step_degree {f g : Polynomial K} {d s : ℕ} (hf : f.degree = ↑d)
    (hg : g.degree < ↑(d + (s+1))) : (step f d s g).degree < ↑(d+s) := by
  rw [degree_lt_iff_coeff_zero] at *
  intro i hi
  rw [step, coeff_sub, coeff_C_mul, coeff_C_mul]
  rcases hi.eq_or_lt with rfl | hi
  · rw [coeff_mul_X_pow, mul_comm, sub_self]
  · rw [hg i (by omega), coeff_mul_X_pow', ite_eq_left (by omega),
      coeff_eq_zero_of_degree_lt (p := f) (n := i-s)
        (by rw [hf]; exact WithBot.coe_lt_coe.mpr (show d < i-s by omega))]
    simp

lemma dvd_step {f g r : Polynomial K} {d s : ℕ} (hf : f.degree = ↑d) (hr : r ∣ f) :
    r ∣ step f d s g ↔ r ∣ g := by
  rw [step, dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr _) _)]
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_eq_degree hf))).dvd_mul_left

def reduceLoop (f : Up I) (d : ℕ) : ℕ → Up I → Up I :=
  Nat.rec (motive := fun _ => Up I → Up I) id fun s prev g => prev (step f d s g)

/-- Pseudo-remainder. -/
def prem (f : Up I) (d : ℕ) (g : Up I) :=
  reduceLoop f d (g.natDegree + 1) g

@[local effect] lemma can_prem :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT f d g, getE (prem (I := I) f d g)) := by
  unfold prem reduceLoop step
  eff

lemma loop_spec {f : Up I} {d : ℕ} {v : I → K} (hf : (atV v f).degree = ↑d)
    (s : ℕ) (g : Up I) (hg : (atV v g).degree < ↑(d+s)) :
    (atV v (reduceLoop f d s g)).degree < ↑d ∧
      ∀ r, r ∣ atV v f → (r ∣ atV v (reduceLoop f d s g) ↔ r ∣ atV v g) := by
  induction s generalizing g with
  | zero => exact ⟨hg, fun _ _ => Iff.rfl⟩
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih (step f d s g) (by rw [step_at]; exact step_degree hf hg)
    refine ⟨h1, fun r hr => (h2 r hr).trans ?_⟩
    rw [step_at]
    exact dvd_step hf hr

lemma degree_at_le (v : I → K) (f : Up I) : (atV v f).degree ≤ ↑f.natDegree :=
  degree_map_le.trans degree_le_natDegree

lemma prem_spec {f : Up I} {d : ℕ} {v : I → K} (hf : (atV v f).degree = ↑d) (g : Up I) :
    (atV v (prem f d g)).degree < ↑d ∧
      ∀ r, r ∣ atV v f → (r ∣ atV v (prem f d g) ↔ r ∣ atV v g) :=
  loop_spec hf _ g (lt_of_le_of_lt (degree_at_le v g)
    (WithBot.coe_lt_coe.mpr (show g.natDegree < d + (g.natDegree+1) by omega)))

lemma prem_zero {f g : Up I} {d : ℕ} {v : I → K} (hf : (atV v f).degree = ↑d) :
    atV v (prem f d g) = 0 ↔ atV v f ∣ atV v g := by
  obtain ⟨h1, h2⟩ := prem_spec hf g
  rw [← h2 _ dvd_rfl]
  constructor
  · intro h; rw [h]; exact dvd_zero _
  · intro h
    by_contra hn
    exact h1.not_ge (hf ▸ degree_le_of_dvd h hn)

lemma prem_root {f g : Up I} {d : ℕ} {v : I → K} (hf : (atV v f).degree = ↑d)
    {x : K} (h : (atV v f).IsRoot x) :
    (atV v (prem f d g)).IsRoot x ↔ (atV v g).IsRoot x := by
  simp only [← dvd_iff_isRoot] at *
  exact (prem_spec hf g).2 _ h

/-! ## A radical test -/

lemma radical_test [IsAlgClosed K] {f h : Polynomial K} {d : ℕ} (hf : f.degree = ↑d) :
    f ∣ h ^ d ↔ ∀ x, f.IsRoot x → h.IsRoot x := by
  constructor
  · intro hfh x hx
    have hx' := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hfh)
    rw [IsRoot, eval_pow] at hx'
    exact of_not_not fun hn => pow_ne_zero d hn hx'
  intro hr
  have hne : f ≠ 0 := by
    intro e
    rw [e] at hf
    simp at hf
  have hs := IsAlgClosed.splits f
  have hc : f.roots.card = d := by
    rw [← hs.natDegree_eq_card_roots]
    exact WithBot.coe_eq_coe.mp ((degree_eq_natDegree hne).symm.trans hf)
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne))
  rw [hs.eq_prod_roots]
  refine dvd_trans (mul_dvd_mul (hu.dvd (a := 1)) dvd_rfl) ?_
  rw [one_mul]
  have ht := Multiset.prod_dvd_prod_of_dvd (S := f.roots) (fun x => X - C x) (fun _ => h)
    (fun x hx => dvd_iff_isRoot.mpr (hr x ((mem_roots hne).mp hx)))
  simpa [hc] using ht

/-! ## Degree conditions -/

@[local effect] lemma dnf_degree_le :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT (f : Up I) (d : WithBot ℕ),
      dnf I (fun _ v => (atV v f).degree ≤ d)) := by
  eff_intro I _ _ f d
  eff_apply dnf_via I (fun _ v =>
    ∀ i ∈ (List.range (f.natDegree+1)).filter (fun i : ℕ => d < ↑i),
      MvPolynomial.aeval v (f.coeff i) = 0)
  · intro w v
    dsimp only
    rw [degree_le_iff_coeff_zero]
    simp only [coeff_at, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h i hi
      by_cases hb : i < f.natDegree+1
      · exact h _ ⟨hb, hi⟩
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · exact fun h _ hi => h _ hi.2
  eff

@[local effect] lemma dnf_zero_at :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT f : Up I,
      dnf I (fun _ v => atV v f = 0)) := by
  eff_intro I _ _ f
  eff_apply dnf_via I (fun _ v => (atV v f).degree ≤ ⊥)
  · simp [degree_eq_bot]
  eff

@[local effect] lemma dnf_degree_eq :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT (f : Up I) (d : ℕ),
      dnf I (fun _ v => (atV v f).degree = ↑d)) := by
  eff_intro I _ _ f d
  eff_apply dnf_via I (fun _ v =>
    (atV v f).degree ≤ ↑d ∧ ¬ MvPolynomial.aeval v (f.coeff d) = 0)
  · intro w v
    dsimp only
    rw [← coeff_at]
    exact ⟨fun h => le_antisymm h.1 (le_degree_of_ne_zero h.2),
      fun h => ⟨h.le, coeff_ne_zero_of_eq_degree h⟩⟩
  eff

/-! ## Eliminating a system of equations and one inequation

Elementary recursion on a degree bound. At each step we ask about
consistency guarded by the degree of some equation being as specified.
-/

def feasible (v : I → K) (l : List (Up I)) (h : Up I) : Prop :=
  ∃ x : K, (∀ g ∈ l, (atV v g).IsRoot x) ∧ ¬(atV v h).IsRoot x

def guarded (v : I → K) (f : Up I) (d : ℕ) (l : List (Up I)) (h : Up I) : Prop :=
  (atV v f).degree = ↑d ∧ feasible v (f :: l) h

lemma guarded_rec [IsAlgClosed K] (v : I → K) (f : Up I) (d : ℕ)
    (l : List (Up I)) (h : Up I) :
    guarded v f d l h ↔
      (atV v f).degree = ↑d ∧
        (((∀ g ∈ l, atV v (prem f d g) = 0) ∧ ¬atV v (prem f d (h ^ d)) = 0) ∨
        (∃ g ∈ l, ∃ j ∈ List.range d, guarded v (prem f d g) j (f :: l) h)) := by
  unfold guarded
  refine and_congr_right fun hf => ?_
  rw [prem_zero (g := h^d) hf, map_pow, radical_test hf]
  simp only [not_forall, List.mem_range, feasible, List.forall_mem_cons]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, hn⟩
    by_cases hall : ∀ g ∈ l, atV v (prem f d g) = 0
    · exact .inl ⟨hall, x, hx, hn⟩
    push Not at hall
    obtain ⟨g, hg, hne⟩ := hall
    have hr := (prem_root hf hx).mpr (hx' g hg)
    refine .inr ⟨g, hg, _, ?_, degree_eq_natDegree hne, x, ⟨hr, hx, hx'⟩, hn⟩
    exact WithBot.coe_lt_coe.mp ((degree_eq_natDegree hne).symm.trans_lt (prem_spec hf g).1)
  · rintro (⟨hall, x, hx, hn⟩ | ⟨_, _, _, _, _, x, ⟨_, hxs⟩, hn⟩)
    · refine ⟨x, ⟨hx, fun g hg => (prem_root hf hx).mp ?_⟩, hn⟩
      simp [hall g hg, IsRoot]
    · exact ⟨x, hxs, hn⟩

lemma dnf_guarded_aux :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT n f d l h,
      ALL (_ : d < n), dnf I (fun _ v => guarded v f d l h)) := by
  eff_intro I _ _
  eff_apply can_nat_induction
  · eff_intro f d l h hd
    eff_abort
    omega
  · eff_intro n ih f d l h hd
    conv => arg 3; arg 2; ext w v; rw [guarded_rec]
    eff_apply dnf_and
    · eff
    eff_apply dnf_or
    · eff
    eff_apply dnf_exists_list
    · eff
    eff_intro g _
    eff_apply dnf_exists_list
    · eff
    eff_intro j hj
    eff_apply ih _ _ _ _ (by rw [List.mem_range] at hj; omega)
    all_goals eff

@[local effect] lemma dnf_guarded :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT f d l h,
      dnf I (fun _ v => guarded v f d l h)) := by
  eff_intro I _ _ f d l h
  eff_apply dnf_guarded_aux I (d+1) f d l h (by omega)
  all_goals eff

lemma feasible_iff [IsAlgClosed K] (v : I → K) (l : List (Up I)) (h : Up I) :
    feasible v l h ↔
      ((∀ g ∈ l, atV v g = 0) ∧ ¬ atV v h = 0) ∨
        ∃ g ∈ l, ∃ d ∈ List.range (g.natDegree+1), guarded v g d l h := by
  simp only [guarded, feasible, List.mem_range, Nat.lt_succ_iff, List.forall_mem_cons]
  constructor
  · rintro ⟨x, hx, hn⟩
    by_cases hall : ∀ g ∈ l, atV v g = 0
    · exact .inl ⟨hall, fun e => hn (by simp [e, IsRoot])⟩
    push Not at hall
    obtain ⟨g, hg, hne⟩ := hall
    refine .inr ⟨g, hg, _, ?_, degree_eq_natDegree hne, x, ⟨hx g hg, hx⟩, hn⟩
    exact WithBot.coe_le_coe.mp ((degree_eq_natDegree hne).symm.trans_le (degree_at_le v g))
  · rintro (⟨hall, hne⟩ | ⟨_, _, _, _, _, x, ⟨_, hx⟩, hn⟩)
    · have : ∃ x, ¬(atV v h).IsRoot x := by
        by_contra! ht
        exact hne (Polynomial.funext fun x => (ht x).trans (eval_zero).symm)
      exact ⟨this.choose, fun g hg => by simp [hall g hg, IsRoot], this.choose_spec⟩
    · exact ⟨x, hx, hn⟩

@[local effect] lemma dnf_feasible :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT l h, dnf I (fun _ v => feasible v l h)) := by
  eff_intro I _ _ l h
  simp_rw [feasible_iff]
  eff

/-! ## Eliminating a variable -/

def uncur : MvPolynomial (I ⊕ Unit) ℤ →+* Up I :=
  (MvPolynomial.aeval (Sum.elim (fun i => C (MvPolynomial.X i)) (fun _ => X))).toRingHom

@[local effect] lemma can_uncur :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT f, getE (uncur (I := I) f)) := by
  unfold uncur
  eff

lemma eval_uncur (v : I → K) (x : K) (f : MvPolynomial (I ⊕ Unit) ℤ) :
    (atV v (uncur f)).eval x = MvPolynomial.aeval (Sum.elim v (fun _ => x)) f := by
  have : (evalRingHom x).comp ((atV v).comp uncur) =
      (MvPolynomial.aeval (Sum.elim v (fun _ : Unit => x))).toRingHom := by
    ext i
    · simp
    cases i <;> simp [atV, uncur]
  exact DFunLike.congr_fun this f

lemma holds_exists (v : I → K) (φ : Formula (I ⊕ Unit)) :
    (∃ x, holds φ (Sum.elim v (fun _ => x))) ↔
      ∃ c ∈ φ, feasible v (c.1.map uncur) (uncur c.2.prod) := by
  unfold holds feasible
  rw [exists_comm]
  simp_rw [IsRoot, List.forall_mem_map, eval_uncur]
  simp [map_list_prod, List.prod_eq_zero_iff, exists_and_left]

lemma dnf_exists :
    Can (ALL (I : Type) [ERep I] (p : Condition (I ⊕ Unit)),
      decEqE I ⟶ₑ dnf _ p ⟶ₑ dnf I (fun w v => ∃ x, p w (Sum.elim v (fun _ => x)))) := by
  eff_intro I _ p _ ep
  eff_obtain φ hφ := ep
  simp_rw [← hφ, holds_exists]
  eff

lemma dnf_exists_tuple :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT n : ℕ, ALL p : Condition (I ⊕ Fin n),
      dnf _ p ⟶ₑ dnf I (fun w v => ∃ x, p w (Sum.elim v x))) := by
  eff_intro I _ _
  eff_apply can_nat_induction
  · eff_intro p _
    let u : I ⊕ Fin 0 → I := Sum.elim id Fin.elim0
    eff_apply dnf_via I (fun w v => p w (v ∘ u))
    · intro w v
      dsimp only
      have hu (x : Fin 0 → w.K) : Sum.elim v x = v ∘ u := by
        funext i
        cases i with
        | inl => rfl
        | inr i => exact Fin.elim0 i
      simp [hu]
    eff_apply dnf_pull _ _ p u
    all_goals eff
  · eff_intro n ih p _
    let u : I ⊕ Fin (n+1) → (I ⊕ Fin n) ⊕ Unit := Sum.elim (fun i => .inl (.inl i))
      (Fin.cases (.inr ()) (fun j => .inl (.inr j)))
    let P : Condition ((I ⊕ Fin n) ⊕ Unit) := fun w z => p w (z ∘ u)
    let Q : Condition (I ⊕ Fin n) := fun w z => ∃ y, P w (Sum.elim z (fun _ => y))
    eff_apply dnf_via I (fun w v => ∃ x, Q w (Sum.elim v x))
    · intro w v
      have hu (x : Fin n → w.K) (y : w.K) :
          Sum.elim (Sum.elim v x) (fun _ => y) ∘ u = Sum.elim v (Fin.cons y x) := by
        funext i
        cases i with
        | inl => rfl
        | inr j => cases j using Fin.cases <;> simp [u]
      simp only [Q, P, hu]
      constructor
      · rintro ⟨x, y, h⟩
        exact ⟨_, h⟩
      · rintro ⟨x, hx⟩
        exact ⟨Fin.tail x, x 0, by simpa using hx⟩
    eff_apply ih Q
    eff_apply dnf_exists _ P
    · eff
    eff_apply dnf_pull _ _ p u
    all_goals eff

end
end OAI.NumberTheory.Transcendence.ACF.QE

namespace OAI.NumberTheory.Transcendence.ACF.QE
open Effective MvPolynomial

noncomputable section

/-! ## From elimination to symbolic descriptions -/

lemma prop_via :
    Can (ALL (w : World) (Γ : Scene w) (p : Condition Symbols) (q : Prop),
      dnf _ p ⟶ₑ ALL (_ : ∀ x, Γ.accepts x → (p w (interp w x) ↔ q)),
        sd Γ q) := by
  eff_intro w Γ p q ep h
  eff_obtain φ hφ := ep
  acf_rep
  eff_use φ
  · eff
  · exact fun x hx => (hφ _ _).trans (h x hx)

abbrev WithY := Symbols ⊕ Unit

def bindY {K : Type} (v : Symbols → K) (y : K) : WithY → K := Sum.elim v (fun _ => y)

attribute [local effect] dnf_holds dnf_and dnf_not dnf_zero

lemma elem_via :
    Can (ALL (w : World) (Γ : Scene w) (p : Condition WithY) (a : w.K),
      dnf _ p ⟶ₑ ALL (_ : ∀ x, Γ.accepts x → ∀ y, p w (bindY (interp w x) y) ↔ a = y),
        sd Γ a) := by
  eff_intro w Γ p a ep h
  eff_obtain φ hφ := ep
  acf_rep
  eff_use φ
  · eff
  · exact fun x hx y => (hφ _ _).trans (h x hx y)

lemma sd_var : Can (ALL (w : World) (Γ : Scene w), INPUT i, sd Γ (Γ.vars i)) := by
  eff_intro w Γ i
  eff_apply elem_via w Γ (fun _ v =>
    aeval v (X (.inl (.inr i.val)) - X (.inr ()) : MvPolynomial WithY ℤ) = 0)
  · intro x hx y
    simp [bindY, interp, sub_eq_zero, hx i]
  eff

/-! ## Quantifying tuples -/

/-- Send symbols for the fresh tuple to dedicated variables. -/
def reindex (m n : ℕ) : Symbols → Symbols ⊕ Fin n := Sum.elim
  (fun a => .inl (.inl a))
  (fun i => if h : m ≤ i ∧ i-m < n then .inr ⟨i-m, h.2⟩ else .inl (.inr i))

lemma reindex_ok {w : World} (Γ : Scene w) {x : ℕ → w.K} (hx : Γ.accepts x)
    {n : ℕ} (y : Fin n → w.K) :
    ∃ x', (Γ.push ⟨n, y⟩).accepts x' ∧
      Sum.elim (interp w x) y ∘ reindex Γ.n n = interp w x' := by
  refine ⟨fun i => Sum.elim (interp w x) y (reindex Γ.n n (.inr i)), ?_, ?_⟩
  · simp only [Scene.push, Scene.accepts]
    intro i
    cases i using Fin.addCases with
    | left j => simp [reindex, interp, not_le_of_gt j.isLt, hx j]
    | right j => simp [reindex]
  · funext i
    cases i <;> rfl

lemma sd_fresh :
    Can (ALL (w : World) (Γ : Scene w) (n : ℕ) (y : Fin n → w.K),
      arity Γ ⟶ₑ sd (Γ.push ⟨n,y⟩) y) := by
  eff_intro w Γ n y h
  unfold arity at h
  acf_rep
  eff_intro i
  acf_via (Γ.push ⟨n,y⟩).vars (Fin.natAdd Γ.n i)
  · eff_apply sd_var
    eff_change getE (Γ.n + i.val)
    eff
  · simp [Scene.push]

variable [EnumQbar]

lemma formula_tuple :
    Can (ALL (w : World) (Γ : Scene w), INPUT n : ℕ,
      ALL p : (Fin n → w.K) → Prop, arity Γ ⟶ₑ sym Γ p ⟶ₑ
      FIND φ : Formula (Symbols ⊕ Fin n), ∀ y x, Γ.accepts x →
        (holds φ (Sum.elim (interp w x) y) ↔ p y)) := by
  eff_intro w Γ n p hΓ ep
  eff_apply find_forall _ (Fin n → w.K)
    (fun y φ => ∀ x, Γ.accepts x → (holds φ (Sum.elim (interp w x) y) ↔ p y))
  · eff
  eff_intro y
  eff_have yp := ep ⟨n,y⟩ y
  · unfold arity at hΓ
    eff_change getE (Γ.n + n)
    eff
  · eff_apply sd_fresh
    eff
  acf_rep at yp
  eff_obtain ψ hψ := yp
  unfold arity at hΓ
  eff_obtain φ hφ := dnf_pull _ _ (fun _ v => holds ψ v) (reindex Γ.n n)
  · eff
  · eff
  · eff
  · unfold reindex; eff
  eff_use φ
  · eff
  intro x hx
  obtain ⟨x', hx', he⟩ := reindex_ok Γ hx y
  simp only [hφ, he]
  exact hψ x' hx'

lemma identify :
    Can (ALL (w : World) (Γ : Scene w) (a : w.K),
      arity Γ ⟶ₑ sym Γ (fun y => a = y) ⟶ₑ sd Γ a) := by
  eff_intro w Γ a _ e
  eff_obtain ψ hψ := formula_tuple w Γ 1 (fun y => a = y 0)
  · eff
  · eff
  · eff_intro δ y _ sy
    eff_apply e δ (y 0)
    · eff
    · acf_rep at sy
      eff_apply sy
      eff
  let u : Symbols ⊕ Fin 1 → WithY := Sum.elim Sum.inl (fun _ => .inr ())
  eff_apply elem_via w Γ (fun _ v => holds ψ (v ∘ u))
  · intro x hx y
    have : bindY (interp w x) y ∘ u = Sum.elim (interp w x) (fun _ => y) := by
      funext i; cases i <;> rfl
    simpa only [this] using hψ (fun _ => y) x hx
  eff_apply dnf_pull _ _ (fun _ v => holds ψ v) u
  all_goals eff

/-! ## Arithmetic -/

abbrev Three := (WithY ⊕ Unit) ⊕ Unit

def stack {K : Type} (z : WithY → K) (a b : K) : Three → K :=
  Sum.elim (Sum.elim z (fun _ => a)) (fun _ => b)

lemma binary :
    Can (ALL (w : World) (Γ : Scene w) (p : Condition Three) (a b c : w.K),
      dnf _ p ⟶ₑ sd Γ a ⟶ₑ sd Γ b ⟶ₑ
      ALL (_ : ∀ v y, p w (stack (bindY v y) a b) ↔ c = y), sd Γ c) := by
  eff_intro w Γ p a b c _ ea eb h
  acf_rep at ea
  acf_rep at eb
  eff_obtain φ hφ := ea
  eff_obtain ψ hψ := eb
  let u₁ : WithY → Three := Sum.elim (fun i => .inl (.inl (.inl i))) (fun _ => .inl (.inr ()))
  let u₂ : WithY → Three := Sum.elim (fun i => .inl (.inl (.inl i))) (fun _ => .inr ())
  let q : Condition Three := fun w z => holds φ (z ∘ u₁) ∧ holds ψ (z ∘ u₂) ∧ p w z
  eff_apply elem_via w Γ (fun w z => ∃ x y, q w (stack z x y))
  · intro v hv z
    have hu₁ (x y : w.K) : stack (bindY (interp w v) z) x y ∘ u₁ =
        Sum.elim (interp w v) (fun _ => x) := by funext i; cases i <;> rfl
    have hu₂ (x y : w.K) : stack (bindY (interp w v) z) x y ∘ u₂ =
        Sum.elim (interp w v) (fun _ => y) := by funext i; cases i <;> rfl
    simp [q, hu₁, hu₂, hφ v hv, hψ v hv, h]
  eff_apply dnf_exists _ (fun w z => ∃ y, q w (Sum.elim z (fun _ => y)))
  · eff
  eff_apply dnf_exists _ q
  · eff
  eff_apply dnf_and
  · eff_apply dnf_pull _ _ (fun _ z => holds φ z) u₁
    all_goals eff
  eff_apply dnf_and
  · eff_apply dnf_pull _ _ (fun _ z => holds ψ z) u₂
    all_goals eff
  eff

/-! ## Assembly -/

lemma logic : Logic where
  sd_var := sd_var
  identify := identify
  static := by
    eff_intro w Γ p
    eff_apply prop_via w Γ (fun _ _ => p)
    · exact fun _ _ => Iff.rfl
    eff [dnf_static]
  sd_not := by
    eff_intro w Γ p ep
    acf_rep at ep
    eff_obtain φ hφ := ep
    eff_apply prop_via w Γ (fun _ v => ¬holds φ v)
    · exact fun x hx => not_congr (hφ x hx)
    eff
  sd_and := by
    eff_intro w Γ p q ep eq
    acf_rep at ep
    acf_rep at eq
    eff_obtain φ hφ := ep
    eff_obtain ψ hψ := eq
    eff_apply prop_via w Γ (fun _ v => holds φ v ∧ holds ψ v)
    · exact fun x hx => and_congr (hφ x hx) (hψ x hx)
    eff
  sd_exists_tuple := by
    eff_intro w Γ n p _ _
    eff_obtain φ hφ := formula_tuple w Γ n p
    · eff
    · eff
    · eff
    eff_apply prop_via w Γ (fun _ v => ∃ y, holds φ (Sum.elim v y))
    · exact fun x hx => exists_congr fun y => hφ y x hx
    eff_apply dnf_exists_tuple _ n (fun _ v => holds φ v)
    all_goals eff
  eq_elem := by
    eff_intro w Γ a b _ ea eb
    acf_rep at ea
    acf_rep at eb
    eff_obtain φ hφ := ea
    eff_obtain ψ hψ := eb
    eff_apply prop_via w Γ (fun _ v => ∃ y, holds φ (bindY v y) ∧ holds ψ (bindY v y))
    · intro x hx
      simp [bindY, hφ x hx, hψ x hx, eq_comm]
    eff_apply dnf_exists _ (fun _ z => holds φ z ∧ holds ψ z)
    all_goals eff
  sd_zero := by
    eff_intro w Γ
    eff_apply elem_via w Γ (fun _ v =>
      aeval v (0 - X (.inr ()) : MvPolynomial WithY ℤ) = 0)
    · intro x hx y
      simp only [map_sub, map_zero, aeval_X, sub_eq_zero]
      rfl
    eff
  sd_one := by
    eff_intro w Γ
    eff_apply elem_via w Γ (fun _ v =>
      aeval v (1 - X (.inr ()) : MvPolynomial WithY ℤ) = 0)
    · intro x hx y
      simp only [map_sub, map_one, aeval_X, sub_eq_zero]
      rfl
    eff
  sd_const := by
    eff_intro w Γ a
    eff_apply elem_via w Γ (fun _ v =>
      aeval v (X (.inl (.inl a)) - X (.inr ()) : MvPolynomial WithY ℤ) = 0)
    · intro x hx y
      simp only [map_sub, aeval_X, sub_eq_zero]
      rfl
    eff
  sd_add := by
    eff_intro w Γ a b _ _
    eff_apply binary w Γ (fun _ z =>
      aeval z (X (.inl (.inr ())) + X (.inr ()) -
        X (.inl (.inl (.inr ()))) : MvPolynomial Three ℤ) = 0) a b
    · simp [stack, bindY, sub_eq_zero]
    all_goals eff
  sd_mul := by
    eff_intro w Γ a b _ _
    eff_apply binary w Γ (fun _ z =>
      aeval z (X (.inl (.inr ())) * X (.inr ()) -
        X (.inl (.inl (.inr ()))) : MvPolynomial Three ℤ) = 0) a b
    · simp [stack, bindY, sub_eq_zero]
    all_goals eff

end
end OAI.NumberTheory.Transcendence.ACF.QE

namespace OAI.NumberTheory.Transcendence.ACF

theorem Logic.assemblyStep [Effective.EnumQbar] : Logic := QE.logic

end OAI.NumberTheory.Transcendence.ACF

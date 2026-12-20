module

public import OAI.NumberTheory.RankCircuits.Modular.Calculus

/-!
# Multiplexing comparisons

For sum of two tensors compared with a common supply tensor, branch on a
word of shared control bits in tensor powers. Approximate each word's target
by handling the two subpowers separately: when a subpower is too short for
the requested precision relative to the whole power, just broadcast it
entrywise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open Filter

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

section
variable [Fintype S] [Nonempty S]

/-- Gate mixtures by an extra label variable at each site; specified on diagonal labels. -/
lemma Mixture.pack {I : Type} {t : I → X → ℚ} (h : ∀ i, Mixture k r L (t i)) :
    ∃ f, Mixture k r (L.prod (Layout.shared id I)) f ∧
      ∀ x i, f (x, fun _ => i) = t i x := by
  have hp (i : I) := (h i).padded
  choose z p e using hp
  choose g loc sm eg using fun i j => Pure.iff.mp (p i j)
  let w j (a : X × (S → I)) := ∏ s, g (a.2 s) j s a.1
  refine ⟨fun a => ∑ j, w j a, ⟨_,inferInstance,w,by simp,?_,fun _ => rfl⟩, ?_⟩
  · intro j
    refine Pure.iff.mpr ⟨fun s a => g (a.2 s) j s a.1, ?_,
      fun _ _ => sm _ _ _ _, fun _ => rfl⟩
    intro s a b h
    dsimp only
    rw [h.2 s rfl]
    exact loc _ _ _ _ _ h.1
  · intro x i
    simp only [w, e, eg]

variable [Fintype Y]

lemma Approx.pack {I : Type} [Fintype I] {t : I → X → ℚ} {d : ℕ}
    (h : ∀ i, Approx (b+d) k r L (t i) M u) (hc : Fintype.card I ≤ 2 ^ d) :
    Approx b k r L (fun x => ∑ i, t i x)
      (M.prod (Layout.shared id I)) (tmul u (shared S I ℚ)) := by
  classical
  choose f m e using h
  obtain ⟨g,hg,eg⟩ := Mixture.pack m
  let N := Layout.shared (id : S → S) I
  have ha : (L.prod (M.prod N)).Local ((L.prod M).prod N) (fun p => ((p.1,p.2.1),p.2.2)) :=
    fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  refine ⟨_, hg.pull ha, fun x => ?_⟩
  have e1 (y : Y) :
      ∑ z, g ((x,y),z) * (u y * shared S I ℚ z) = ∑ i, f i (x,y) * u y := by
    simpa only [eg] using show
        ∑ z, g ((x,y),z) * (u y * shared S I ℚ z) =
        ∑ i, g ((x,y),fun _ => i) * u y from
      (Finset.sum_congr rfl fun z _ =>
        (mul_assoc _ _ _).symm.trans (mul_comm _ _)).trans
        (Layout.sum_shared_mul (fun z => g ((x,y),z) * u y))
  simp only [applyK_eq, Fintype.sum_prod_type, tmul_apply, e1]
  rw [Finset.sum_comm (f := fun y i => f i (x,y) * u y), ← Finset.sum_sub_distrib]
  simp_rw [← applyK_eq]
  exact Error.sum (fun i => e i x) hc

variable [Fintype X]

lemma Mixture.entries (L : Layout S X) (ht : ∀ x, Small k (t x))
    (hc : Fintype.card X ≤ 2^r) : Mixture k r L t := by
  classical
  exact ⟨X, inferInstance, _, hc, fun x =>
    (Pure.const L (ht x)).mul (Pure.eq L.local_id (L.local_const L x)), by simp⟩

/-- Broadcast the target entries. -/
lemma Approx.entries (ht : ∀ x, Small k (t x)) (hc : Fintype.card X ≤ 2 ^ r)
    (hu : ∃ y, u y = 1) : Approx b k r L t M u := by
  classical
  obtain ⟨y,hy⟩ := hu
  let A := L.prod M
  refine ⟨_, ((Mixture.entries L ht hc).pull (L.local_fst M)).mul
    (Pure.eq (L.local_snd M) (A.local_const M y)).mix, fun x => ?_⟩
  simpa [applyK_eq, hy] using (Error.zero (b := b))

/-- Uniform precision in `n` for all subpowers. -/
lemma Comparison.uniform (h : Comparison L t M u) (ht : ∀ x, Small k (t x))
    (hu : ∃ y, u y = 1) (b : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ k' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
      Approx (b*n) (k'*n) (n/c) (L.pow m) (tpow t m) (M.pow m) (tpow u m) := by
  let a := (Fintype.card X + 1) * c
  obtain ⟨d,h⟩ := h.get (b*a) hc
  obtain ⟨m₀,h⟩ := eventually_atTop.mp h
  refine ⟨max k d, ?_⟩
  filter_upwards [eventually_ge_atTop (a*m₀)] with n hn m hm
  by_cases hl : a*m ≤ n
  · have hr : Fintype.card X * m ≤ n/c := by
      rw [Nat.le_div_iff_mul_le hc, mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans hl
    obtain ⟨y,hy⟩ := hu
    exact Approx.entries
      (fun x => (Small.pow_entries ht x).mono (Nat.mul_le_mul (le_max_left ..) hm))
      ((card_words X m).trans (pow_le_pow_right₀ one_le_two hr))
      ⟨fun _ => y, by simp [hy]⟩
  · have hm₀ : m₀ ≤ m :=
      le_of_not_gt fun e => hl ((Nat.mul_le_mul_left _ e.le).trans hn)
    exact (h m hm₀).mono
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (le_of_not_ge hl))
      (Nat.mul_le_mul (le_max_right ..) hm)
      (Nat.div_le_div_right hm)

private lemma uniform_two
    (h : Comparison L t M u) (h' : Comparison L t' M u)
    (ht : ∀ x, Small k (t x)) (ht' : ∀ x, Small k (t' x))
    (hu : ∀ y, Small k (u y)) (hu' : ∃ y, u y = 1)
    (b : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ k' : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ m' ≤ n,
      Approx (b*n) (k'*n) (n/c)
        ((L.pow m).prod (L.pow m')) (tmul (tpow t m) (tpow t' m'))
        ((M.pow m).prod (M.pow m')) (tmul (tpow u m) (tpow u m')) := by
  let d := Fintype.card Y + Fintype.card X
  have hc' : 0 < c*2 := by positivity
  obtain ⟨j,h⟩ := h.uniform ht hu' (b+1+k) hc'
  obtain ⟨j',h'⟩ := h'.uniform ht' hu' (b+d+j*Fintype.card S+2+k) hc'
  refine ⟨j+j'+d, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h, h'] with n hn a a' m hm m' hm'
  specialize a m hm
  specialize a' m' hm'
  rw [add_mul] at a a'
  refine Approx.trans_scale hn
    (a.spectator _ (v := tpow t' m')
      (fun x => (Small.pow_entries ht' x).mono (Nat.mul_le_mul_left _ hm')))
    (a'.spectator_left _ (v := tpow u m)
      (fun x => (Small.pow_entries hu x).mono (Nat.mul_le_mul_left _ hm)))
    ?_
  dsimp only [d]
  rw [Fintype.card_prod, add_mul, pow_add]
  exact Nat.mul_le_mul
    ((card_words Y m).trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hm)))
    ((card_words X m').trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hm')))

end

private lemma split {n : ℕ} (w : Fin n → Bool) :
    ∃ (m m' : ℕ), m ≤ n ∧ m' ≤ n ∧
      ∀ (X : Type) (L : Layout S X),
        ∃ e : (Fin n → X) ≃ (Fin m → X) × (Fin m' → X),
          (L.pow n).Local ((L.pow m).prod (L.pow m')) e ∧
          ∀ (t : Bool → X → ℚ) x,
            ∏ i, t (w i) (x i) =
              tmul (tpow (t true) m) (tpow (t false) m') (e x) := by
  let p i := w i = true
  let a := Fintype.equivFin {i // p i}
  let b := Fintype.equivFin {i // ¬p i}
  refine ⟨Fintype.card {i // p i}, Fintype.card {i // ¬p i},
    (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le,
    (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le,
    fun X L => ?_⟩
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun _ => X)).trans
    (Equiv.prodCongr (a.arrowCongr (Equiv.refl X)) (b.arrowCongr (Equiv.refl X))),
    fun _ _ _ h => ⟨fun i => h (a.symm i), fun i => h (b.symm i)⟩,
    fun t x => ?_⟩
  rw [tmul_apply, tpow_apply, tpow_apply, ← Fintype.prod_subtype_mul_prod_subtype p]
  symm
  refine congrArg₂ (· * ·) (Fintype.prod_equiv a.symm _ _ (fun i => ?_))
    (Fintype.prod_equiv b.symm _ _ (fun i => ?_))
  · rw [show w (a.symm i) = true from (a.symm i).property]
    rfl
  · rw [show w (b.symm i) = false from Bool.eq_false_iff.mpr (b.symm i).property]
    rfl

private lemma shared_split (S : Type) (n : ℕ)
    (p : Fin n → S → Bool) :
    ∏ i, shared S Bool ℚ (p i) = shared S (Fin n → Bool) ℚ (fun s i => p i s) := by
  classical
  simp only [shared, Finset.prod_boole, Finset.mem_univ, forall_true_left]
  exact if_congr
    ⟨fun h _ _ => funext (fun i => h i _ _), fun h i s t => congrFun (h s t) i⟩
    rfl rfl

private lemma sum_two [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    {t : Bool → X → ℚ} (h : ∀ i, Comparison L (t i) M u)
    (ht : ∀ i x, Small k (t i x))
    (hu : ∀ y, Small k (u y)) (hu' : ∃ y, u y = 1) :
    Comparison L (fun x => ∑ i, t i x)
      (M.prod (Layout.shared id Bool)) (tmul u (shared S Bool ℚ)) := by
  intro c hc
  obtain ⟨j,e⟩ := uniform_two (h true) (h false) (ht true) (ht false) hu hu' (c+1) hc
  refine ⟨j, e.mono fun n a => ?_⟩
  rw [add_mul, one_mul] at a
  have aw (w : Fin n → Bool) :
      Approx (c*n+n) (j*n) (n/c)
        (L.pow n) (fun x => ∏ i, t (w i) (x i)) (M.pow n) (tpow u n) := by
    obtain ⟨m,m',hm,hm',hs⟩ := split (S := S) w
    obtain ⟨f,hf,ef⟩ := hs X L
    obtain ⟨g,hg,eg⟩ := hs Y M
    exact (a m hm m' hm').pull_eq f hf g hg (ef t) (eg fun _ => u)
  have ac : Fintype.card (Fin n → Bool) ≤ 2 ^ n := by simp
  refine (Approx.pack aw ac).pull_eq id (L.pow n).local_id
    ((Equiv.arrowProdEquivProdArrow (Fin n) _ _).trans
      (Equiv.prodCongr (Equiv.refl (Fin n → Y)) (Equiv.piComm (fun _ _ => Bool))))
    ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨fun i => (h i).1, fun s e => funext (fun i => (h i).2 s e)⟩
  · intro x
    exact Fintype.prod_sum (fun i b => t b (x i))
  · intro p
    simp only [tmul_apply, tpow_apply, Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·) rfl (shared_split S n (fun i => (p i).2))

lemma comparison_add [Finite S] [Nonempty S] [Finite X] [Finite Y]
    (h : Comparison L t M u) (h' : Comparison L t' M u)
    (hu : ∀ y, Whole (u y)) (hu' : ∃ y, u y = 1) :
    Comparison L (fun x => t x + t' x)
      (M.prod (Layout.shared id Bool)) (tmul u (shared S Bool ℚ)) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let z (i : Bool) := if i then t else t'
  have hz (i) : Comparison L (z i) M u := by
    cases i
    · exact h'
    · exact h
  obtain ⟨d,hd,hw⟩ := Whole.clear (fun p : Bool × X => z p.1 p.2)
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  obtain ⟨j,hj⟩ := Small.exists_forall hu
  refine (Comparison.unscale _ _ (show (d : ℚ) ≠ 0 by positivity)).trans ?_
  have a := sum_two (t := fun i x => z i x * d)
    (fun i => (Comparison.scalar _ _ _).trans (hz i))
    (fun i x => (hk (i,x)).mono (le_max_left k j))
    (fun y => (hj y).mono (le_max_right ..)) hu'
  simp only [Fintype.sum_bool, ← add_mul] at a
  exact a

end OAI.NumberTheory.RankCircuits.Modular

module
public import OAI.NumberTheory.RankCircuits.XL.North.Chill

/-! # Graded-line action and tame characters -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

/-- Fractional action on x, reduced. Multiplicative in x, crossed multiplicative in g.
For inertia, depends only on the norm of x. -/
@[expose] def hue (g : GLoc p) (x : QL p) : kL p := small p (g x / x)

variable {p} {x y : QL p} {g h : GLoc p}

private lemma norm_ratio (g : GLoc p) (x : QL p) : ‖g x / x‖ ≤ 1 := by
  rw [norm_div, norm_gloc]
  exact div_self_le_one _

lemma hue_ne_zero (g : GLoc p) (hx : x ≠ 0) : hue p g x ≠ 0 := by
  rw [hue, small_ne_zero, norm_div, norm_gloc, div_self (norm_ne_zero_iff.mpr hx)]

lemma hue_one_iff (hx : x ≠ 0) : hue p g x = 1 ↔ ‖g x - x‖ < ‖x‖ := by
  rw [hue, ← small_one p, small_eq_iff p (norm_ratio ..) (by simp),
    div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.mpr hx)]

lemma wild_iff_hue : g ∈ wild p ↔ ∀ x, x ≠ 0 → hue p g x = 1 := by
  rw [mem_wild_iff]
  exact forall₂_congr fun x hx => (hue_one_iff hx).symm

lemma hue_mul (g : GLoc p) (x y : QL p) : hue p g (x*y) = hue p g x * hue p g y := by
  unfold hue
  rw [map_mul, ← div_mul_div_comm, small_mul p (norm_ratio ..) (norm_ratio ..)]

lemma hue_pow (g : GLoc p) (x : QL p) (n : ℕ) : hue p g (x^n) = hue p g x ^ n := by
  unfold hue
  rw [map_pow, ← div_pow, small_pow]

lemma hue_zpow (g : GLoc p) (x : QL p) (n : ℤ) : hue p g (x^n) = hue p g x ^ n := by
  unfold hue
  rw [map_zpow₀, ← div_zpow]
  cases n <;> simp

lemma hue_congr (hg : g ∈ inertia p) (hxy : ‖x‖ = ‖y‖) : hue p g x = hue p g y := by
  obtain rfl | hy := eq_or_ne y 0
  · have : x = 0 := by simpa using hxy
    rw [this]
  have he : ‖x/y‖ = 1 := by rw [norm_div, hxy, div_self (norm_ne_zero_iff.mpr hy)]
  have hc : hue p g (x/y) = 1 :=
    (hue_one_iff (norm_pos_iff.mp (by rw [he]; exact one_pos))).mpr (by
      rw [he]; exact (mem_inertia_iff p).mp hg _ he.le)
  rw [← div_mul_cancel₀ x hy, hue_mul, hc, one_mul]

lemma hue_comp (g h : GLoc p) (x : QL p) :
    hue p (g*h) x = hue p g x * air p g (hue p h x) := by
  unfold hue
  rw [air_small, ← small_mul p (norm_ratio ..) (by rw [norm_gloc]; exact norm_ratio ..)]
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have hx' : g x ≠ 0 := (map_ne_zero_iff g g.injective).mpr hx
  rw [map_div₀, mul_comm, div_mul_div_cancel₀ hx']
  rfl

lemma hue_comp_of_inertia (hg : g ∈ inertia p) (h : GLoc p) (x : QL p) :
    hue p (g*h) x = hue p g x * hue p h x := by
  rw [hue_comp, (air_eq_one p).mpr hg]
  rfl

lemma hue_conj (hg : g ∈ inertia p) (f : GLoc p) (x : QL p) :
    hue p (f*g*f⁻¹) x = air p f (hue p g x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [hue]
  apply mul_right_cancel₀ (hue_ne_zero f hx)
  rw [← hue_comp_of_inertia (Subgroup.Normal.conj_mem inferInstance g hg f), inv_mul_cancel_right,
    hue_comp, mul_comm]

variable {n : ℕ}

lemma level_ne_zero (hn : ¬(p : ℕ) ∣ n) : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)

lemma p_cast_ne_zero (p : Nat.Primes) : ((p : ℕ) : QL p) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.2.ne_zero

lemma nonzero_radical (hn : n ≠ 0) (hx : x^n = (p : ℕ)) : x ≠ 0 :=
  fun e => p_cast_ne_zero p (hx.symm.trans (by rw [e,zero_pow hn]))

lemma exists_radical (p : Nat.Primes) (hn : n ≠ 0) : ∃ x : QL p, x^n = (p : ℕ) :=
  IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hn)

lemma tame_action (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) :
    g x = via p (zeta n) ^ (tame p n g).val * x := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  have hx0 := nonzero_radical (level_ne_zero hn) hx
  have h : (g x / x)^n = 1 := by rw [div_pow, ← map_pow, hx, map_natCast, div_self (p_cast_ne_zero _)]
  have hz := via_primitive p (level_ne_zero hn)
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one h
  let P (a : ZMod n) := ∀ y : QL p, y^n = (p : ℕ) → g y = via p (zeta n)^a.val * y

  have hP : P i := by
    intro y hy
    have r : (y/x)^n = 1 := by rw [div_pow, hx, hy, div_self (p_cast_ne_zero _)]
    calc
      g y = g (y/x*x) := by rw [div_mul_cancel₀ _ hx0]
      _ = _ := by rw [map_mul, inertia_root p hg r hn, root_nat hz.pow_eq_one, hi]; ring
  rw [tame, ite_eq_left ⟨hn,hg⟩]
  exact Classical.epsilon_spec (show ∃ a, P a from ⟨_,hP⟩) x hx

lemma tame_inadmissible (g : GLoc p) (hd : (p : ℕ) ∣ n) : tame p n g = 0 := by
  simp [tame,hd]

lemma tame_eq_iff (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) {a : ZMod n} :
    tame p n g = a ↔ g x = via p (zeta n)^a.val * x := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  rw [tame_action hg hn hx]
  exact ((root_injective (via_primitive p (level_ne_zero hn))).eq_iff.trans Iff.rfl).symm.trans
    (mul_left_inj' (nonzero_radical (level_ne_zero hn) hx)).symm

lemma hue_radical (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) :
    hue p g x = small p (via p (zeta n)) ^ (tame p n g).val := by
  rw [hue, tame_action hg hn hx, mul_div_cancel_right₀ _ (nonzero_radical (level_ne_zero hn) hx),
    small_pow]

lemma primitive_small_zeta (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p (via p (zeta n))) n :=
  primitive_small p (via_primitive p (level_ne_zero hn)) hn

lemma hue_formula (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) {m : ℤ}
    (hx : ‖x‖^n = ‖((p : ℕ) : QL p)‖ ^ m) :
    hue p g x = (small p (via p (zeta n)) ^ (tame p n g).val) ^ m := by
  obtain ⟨y,hy⟩ := exists_radical p (level_ne_zero hn)
  rw [← hue_radical hg hn hy, ← hue_zpow]
  refine hue_congr hg ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (level_ne_zero hn)).mp ?_)
  rw [hx, ← norm_pow, ← zpow_natCast, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast, hy, norm_zpow]

lemma tame_mul (hg : g ∈ inertia p) (hh : h ∈ inertia p) (n : ℕ) :
    tame p n (g*h) = tame p n g + tame p n h := by
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  have hz := primitive_small_zeta hd
  apply root_injective hz
  dsimp only
  rw [root_add hz.pow_eq_one, ← hue_radical hg hd hx, ← hue_radical hh hd hx,
    ← hue_comp_of_inertia hg, hue_radical (Subgroup.mul_mem _ hg hh) hd hx]

lemma tame_one (p : Nat.Primes) (n : ℕ) : tame p n 1 = 0 := by
  simpa using (tame_mul (inertia p).one_mem (inertia p).one_mem n).symm

lemma tame_inv (hg : g ∈ inertia p) (n : ℕ) : tame p n g⁻¹ = -tame p n g :=
  eq_neg_of_add_eq_zero_left (by rw [← tame_mul ((inertia p).inv_mem hg) hg, inv_mul_cancel, tame_one])

lemma tame_pow (hg : g ∈ inertia p) (n m : ℕ) : tame p n (g^m) = m * tame p n g := by
  induction m with
  | zero => simp [tame_one]
  | succ m ih => rw [pow_succ, tame_mul ((inertia p).pow_mem hg m) hg, ih,
      Nat.cast_succ, add_mul, one_mul]

lemma Froben.tame_conj {f : GLoc p} (hf : Froben p f) (hg : g ∈ inertia p) (n : ℕ) :
    tame p n (f*g*f⁻¹) = (p : ℕ) * tame p n g := by
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  have hz := primitive_small_zeta hd
  apply root_injective hz
  dsimp only
  rw [root_mul hz.pow_eq_one, root_nat hz.pow_eq_one, pow_right_comm,
    ← hue_radical hg hd hx, ← hue_radical (Subgroup.Normal.conj_mem inferInstance g hg f) hd hx,
    hue_conj hg, (air_eq_drift p).mpr hf, drift_apply]

lemma tame_cast (hn : ¬(p : ℕ) ∣ n) {m : ℕ} (d : m ∣ n) (g : GLoc p) :
    ZMod.castHom d (ZMod m) (tame p n g) = tame p m g := by
  by_cases hg : g ∈ inertia p
  swap
  · simp [tame,hg]
  have hm : ¬(p : ℕ) ∣ m := fun h => hn (h.trans d)
  have : NeZero n := ⟨level_ne_zero hn⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  obtain ⟨k,hk⟩ := d
  rw [mul_comm] at hk
  have hk0 : k ≠ 0 := fun e => level_ne_zero hn (hk.trans (by rw [e,zero_mul]))
  have hy : (x ^ k)^m = (p : ℕ) := by rw [← pow_mul, ← hk, hx]
  have hz : zeta n ^ k = zeta m := by rw [hk,zeta_pow hk0]
  symm
  rw [tame_eq_iff hg hm hy, map_pow, tame_action hg hn hx, mul_pow, pow_right_comm _ _ k,
    ← map_pow, hz, root_cast (via_primitive p (level_ne_zero hm)).pow_eq_one]

lemma locally_tame (p : Nat.Primes) (n : ℕ) : IsLocallyConstant (fun g : inertia p => tame p n g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_eval _ g.val x)] with h hh
  exact (tame_eq_iff h.2 hd hx).mpr (hh.trans (tame_action g.2 hd hx))

lemma tame_wild (hg : g ∈ wild p) (n : ℕ) : tame p n g = 0 := by
  by_cases hd : (p : ℕ) ∣ n
  · exact tame_inadmissible _ hd
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  apply root_injective (primitive_small_zeta hd)
  dsimp only
  rw [← hue_radical (wild_le_inertia p hg) hd hx, (wild_iff_hue.mp hg) x
      (nonzero_radical (level_ne_zero hd) hx)]
  simp

lemma wild_of_tame (hg : g ∈ inertia p)
    (h : ∀ n, ¬(p : ℕ) ∣ n → tame p n g = 0) : g ∈ wild p := by
  refine wild_iff_hue.mpr fun x hx => ?_
  obtain ⟨d,m,hd,e⟩ := norm_rational hx
  obtain ⟨a,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p p.2.ne_one
  rw [pow_mul, ← norm_pow] at e
  apply iterateFrobenius_inj _ p a
  rw [map_one, iterateFrobenius_def, ← hue_pow, hue_formula hg hn e, h n hn]
  simp

/-- If x has valuation 1/d and a list of d elements contains the inertia orbit,
the list is the whole orbit. -/
lemma fills_orbit {ι : Type*} [Finite ι] {d : ℕ}
    (hx : ‖x‖ ^ d = ‖((p : ℕ) : QL p)‖) (f : ι → QL p) (hc : Nat.card ι ≤ d)
    (h : ∀ g ∈ inertia p, ∃ i, f i = g x) (i : ι) :
    ∃ g ∈ inertia p, g x = f i := by
  have ee : (Set.range fun g : inertia p => (g : GLoc p) x) = Set.range f := by
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun g => h g g.2)
      ?_ (Set.finite_range _)
    apply le_trans _ (hc.trans (orbit_lower hx))
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  obtain ⟨g,hg⟩ := ee.symm.subset (Set.mem_range_self i)
  exact ⟨g,g.2,hg⟩

lemma tame_onto (hn : ¬(p : ℕ) ∣ n) (a : ZMod n) : ∃ g ∈ inertia p, tame p n g = a := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  obtain ⟨g,hg,e⟩ := fills_orbit (show ‖x‖^n = _ by rw [← norm_pow,hx])
    (fun a : ZMod n => via p (zeta n)^a.val * x) (by simp [Nat.card_eq_fintype_card])
    (fun g hg => ⟨_, (tame_action hg hn hx).symm⟩) a
  exact ⟨g,hg,(tame_eq_iff hg hn hx).mpr e⟩

lemma joint_tame {S : Set (GLoc p)} (hc : IsClosed S) (a : ∀ n : ℕ, ZMod n)
    (ha : ∀ n, ¬(p : ℕ) ∣ n → ∀ m (d : m ∣ n), ZMod.castHom d (ZMod m) (a n) = a m)
    (h : ∀ n, ¬(p : ℕ) ∣ n → ∃ g ∈ inertia p, g ∈ S ∧ tame p n g = a n) :
    ∃ g ∈ inertia p, g ∈ S ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n g = a n := by
  let I := {n : ℕ // ¬(p : ℕ) ∣ n}
  let o : I := ⟨1,p.2.not_dvd_one⟩
  have : Nonempty I := ⟨o⟩
  let T (i : I) : Set (inertia p) := {g | g.val ∈ S ∧ tame p i.1 g = a i.1}
  have htc (i) : IsClosed (T i) := (hc.preimage continuous_subtype_val).inter
    (isClosed_eq (locally_tame p i.1).continuous continuous_const)
  have mono (i j : I) (d : i.1 ∣ j.1) : T j ⊆ T i := fun g hg =>
    ⟨hg.1, by rw [← tame_cast j.2 d, hg.2, ha _ j.2]⟩

  have hd : Directed (· ⊇ ·) T := fun i j =>
    ⟨⟨i.1*j.1, by rw [p.2.dvd_mul]; exact not_or.mpr ⟨i.2,j.2⟩⟩,
      mono _ _ (dvd_mul_right ..), mono _ _ (dvd_mul_left ..)⟩
  have hne (i : I) : (T i).Nonempty := by
    obtain ⟨g,hg,hg'⟩ := h i.1 i.2
    exact ⟨⟨g,hg⟩,hg'⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hne (fun i => (htc i).isCompact) htc
  exact ⟨g,g.2,(Set.mem_iInter.mp hg o).1,
    fun n hn => (Set.mem_iInter.mp hg ⟨n,hn⟩).2⟩

lemma choose_tide (p : Nat.Primes) :
    ∃ t ∈ inertia p, ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1 := by
  simpa using joint_tame (p := p) isClosed_univ (fun _ => 1)
    (fun _ _ _ _ => map_one _) (fun n hn => by simpa using tame_onto hn 1)

lemma div_wild (hg : g ∈ inertia p) (hh : h ∈ inertia p)
    (he : ∀ n, ¬(p : ℕ) ∣ n → tame p n g = tame p n h) : g / h ∈ wild p :=
  wild_of_tame ((inertia p).div_mem hg hh) fun n hn => by
    rw [div_eq_mul_inv, tame_mul hg ((inertia p).inv_mem hh), tame_inv hh, he _ hn, add_neg_cancel]

lemma generates_tide {t : GLoc p} (ht : t ∈ inertia p) (he : ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1)
    (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p))) (hw : wild p ≤ H) (hm : t ∈ H) :
    inertia p ≤ H := by
  intro g hg
  obtain ⟨h,hi,hh,e⟩ := joint_tame hc (fun n => tame p n g)
    (fun _ hn _ d => tame_cast hn d g) (fun n hn => by
      have : NeZero n := ⟨level_ne_zero hn⟩
      exact ⟨t^(tame p n g).val, (inertia p).pow_mem ht _, H.pow_mem hm _,
        by rw [tame_pow ht, he _ hn, mul_one, ZMod.natCast_zmod_val]⟩)
  simpa using H.mul_mem (hw (div_wild hg hi (fun _ hn => (e _ hn).symm))) hh

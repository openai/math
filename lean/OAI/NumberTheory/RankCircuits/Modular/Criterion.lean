module

public import OAI.NumberTheory.RankCircuits.Modular.Normalization
public import OAI.NumberTheory.RankCircuits.Modular.Padding

/-!
# Exact price criterion for modular comparison

Add one shared bit on the supply side to turn price inequalities strict
(where needed) and make the supply universal. Amortize that bit over
large packets; its power can be removed by broadcasting from the mixture
budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter

variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
  {t : X → ℚ} {u : Y → ℚ}

private abbrev bit (S : Type) := Layout.shared (id : S → S) Bool
private abbrev diag (S : Type) := shared S Bool ℚ

private lemma diag_small (x) : Small 0 (diag S x) := by
  unfold diag shared
  split
  · exact Small.one
  · exact Small.zero

private lemma costing [Fintype S] [Nonempty S] [Finite X] [Finite Y]
    {W : Finset S → ℝ} (p : Price W (trivAV ℚ))
    (h : p.val L t ≤ p.val M u)
    (hs : p.val (M.prod (bit S)) (tmul u (diag S)) ≤ ↑(Real.log 2)) :
    p.val L t < ↑(Real.log 2) := by
  classical
  have hw := p.width_nonneg Finset.univ Finset.univ_nonempty
  rcases hw.eq_or_lt with e | hw
  · have h₀ := p.val_le_of_entry_le (L := L) (T := t) (b := 0) Finset.univ_nonempty
      (by simp) (fun x => by
        rw [← logBot_one]
        exact logBot_mono ((trivAV ℚ).nonneg _) (trivAV_le_one _))
    rw [← e, zero_mul, zero_add] at h₀
    exact h₀.trans_lt (WithBot.coe_lt_coe.mpr (Real.log_pos one_lt_two))
  · have cost : p.val (bit S) (diag S) = ↑(W Finset.univ * Real.log 2) := by
      simpa using p.val_shared id Bool
    rw [p.val_tmul, cost] at hs
    by_contra! hn
    have he := (add_le_add (hn.trans h) le_rfl).trans hs
    rw [← WithBot.coe_add, WithBot.coe_le_coe, add_le_iff_nonpos_right] at he
    exact (mul_pos hw (Real.log_pos one_lt_two)).not_ge he

private lemma slack [Fintype S] [Nonempty S] [Finite X] [Finite Y]
    (ht : ∀ x, Whole (t x)) (hu : ∀ y, Whole (u y)) (hunit : ∃ y, u y = 1)
    (h : ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), Respects p → p.val L t ≤ p.val M u) :
    Comparison L t (M.prod (bit S)) (tmul u (diag S)) := by
  obtain ⟨y,hy⟩ := hunit
  have whole x : Whole (tmul u (diag S) x) := by
    have := (diag_small x.2).whole
    rw [pow_zero, mul_one] at this
    exact (hu x.1).mul this
  have unit : ∃ x, tmul u (diag S) x = 1 :=
    ⟨(y,fun _ => true), by simp [diag, shared, hy]⟩
  have label : (M.prod (bit S)).Res (tmul u (diag S)) (bit S) (diag S) := by
    have f : (bit S).Local (M.prod (bit S)) (fun z => (y,z)) :=
      fun _ _ _ h => ⟨M.refl .., h⟩
    simpa [hy] using Layout.res_pull (tmul u (diag S)) f
  have a := comparison_of_prices (L := L) (t := t) whole unit label Nat.zero_lt_one
    (fun p hp hs => by simpa using costing p (h p hp) hs)
  obtain ⟨n,hn,cmp⟩ := ((eventually_gt_atTop 0).and a).exists
  rw [one_mul] at cmp
  exact Comparison.root_base hn ht unit cmp

private lemma integral [Fintype S] [Nonempty S] [Finite X] [Fintype Y]
    (ht : ∀ x, Whole (t x)) (hu : ∀ y, Whole (u y)) (hunit : ∃ y, u y = 1)
    (h : ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), Respects p → p.val L t ≤ p.val M u) :
    Comparison L t M u := by
  classical
  refine Comparison.of_blocks ht hunit (fun c hc => ?_)
  let d := Fintype.card (S → Bool)
  let q := c * (1+d)
  have hq : 0 < q := by unfold q; positivity
  have cmp := slack (L := L.pow q) (M := M.pow q)
    (whole_pow ht q) (whole_pow hu q) (unit_pow hunit q) (fun p hp => by
      rw [p.val_tpow, p.val_tpow]
      exact nsmul_le_nsmul_right (h p hp) q)
  obtain ⟨k,a⟩ := cmp.get (c*q) Nat.zero_lt_one
  refine ⟨k+d,q,hq,a.mono fun n ap => ?_⟩
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q → Y) (fun _ => S → Bool)
  have loc : (((M.pow q).pow n).prod ((bit S).pow n)).Local
      (((M.pow q).prod (bit S)).pow n) e.symm :=
    fun _ _ _ h i => ⟨h.1 i,h.2 i⟩
  have eq x : tmul (tpow (tpow u q) n) (tpow (diag S) n) x =
      tpow (tmul (tpow u q) (diag S)) n (e.symm x) := Finset.prod_mul_distrib.symm
  have a₁ := ap.pull_eq id ((L.pow q).pow n).local_id e.symm loc (fun _ => rfl) eq
  have a₂ := a₁.discard (Small.pow_entries (diag_small (S := S))) (card_words _ n)
  obtain ⟨f,f1,f2⟩ := repack_mul L t q n
  obtain ⟨g,g1,g2⟩ := repack_mul M u q n
  refine (a₂.pull_eq f f1 g g1 f2 g2).mono (by rw [mul_assoc c q n]) ?_ ?_
  · rw [zero_mul, add_zero, ← add_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hq)
  · change n / 1 + d*n ≤ c*(1+d)*n/c
    rw [mul_assoc, Nat.mul_div_cancel_left _ hc, add_mul, one_mul, Nat.div_one]

/-- The modular preorder is determined by all respecting prices. -/
theorem comparison_iff [Finite S] [Nonempty S] [Finite X] [Finite Y] :
    Comparison L t M u ↔
      ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), Respects p → p.val L t ≤ p.val M u := by
  refine ⟨fun h _ _ hp => hp h, fun h => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · exact Comparison.zero L M u
  have hu : u ≠ 0 := by
    obtain ⟨_,p,hp⟩ := exists_price S
    exact p.val_eq_bot.not.mp
      (ne_bot_of_le_ne_bot (p.val_eq_bot.not.mpr ht) (h p hp))
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  obtain ⟨t',wt,_,tt',t't⟩ := normalize L ht
  obtain ⟨u',wu,unit,uu',u'u⟩ := normalize M hu
  exact tt'.trans ((integral wt wu unit (fun p hp =>
    (hp t't).trans ((h p hp).trans (hp uu')))).trans u'u)

end OAI.NumberTheory.RankCircuits.Modular

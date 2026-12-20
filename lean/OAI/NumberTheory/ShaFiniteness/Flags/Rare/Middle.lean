module

public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

/-!
# Two bit pairs and common disagreement

A balanced bit pair of disagreement at most 2p can use a middle bit to
realize two pairs of disagreement exactly p. All such pairs are conjugate
by gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

lemma exists_prob_between {p q r : TapeBits → Prop}
    (lp : Local p) (lq : Local q) (lr : Local r) (h : p ≤ q)
    (hp : prob p ≤ prob r) (hq : prob r ≤ prob q) :
    ∃ c, Local c ∧ p ≤ c ∧ c ≤ q ∧ prob c = prob r := by
  classical
  obtain ⟨B,d⟩ := lp.prod (lq.prod lr)
  obtain ⟨u,e⟩ := (Reg.raw B).factor d
  let P x := (u x).1
  let Q x := (u x).2.1
  let R x := (u x).2.2
  let s := Reg.raw B
  have ep : p = fun w => P (s w) := congrArg (fun z w => (z w).1) e
  have eq : q = fun w => Q (s w) := congrArg (fun z w => (z w).2.1) e
  have er : r = fun w => R (s w) := congrArg (fun z w => (z w).2.2) e
  rw [ep, eq] at h ⊢
  rw [ep, er] at hp
  rw [eq, er] at hq
  rw [er]
  have inc : (Finset.univ.filter P) ⊆ Finset.univ.filter Q := by
    intro x
    obtain ⟨w,rfl⟩ := s.surjective x
    simpa using h w
  rw [s.balanced.prob_eq_frac, s.balanced.prob_eq_frac, frac_card, frac_card,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_le] at hp hq
  obtain ⟨C,hC1,hC2,card⟩ := Finset.exists_subsuperset_card_eq inc hp hq
  refine ⟨_, s.isLocal.map (· ∈ C), fun w hw => hC1 (by simpa),
    fun w hw => by simpa using hC2 hw, ?_⟩
  rw [s.balanced.prob_eq_frac (· ∈ C), s.balanced.prob_eq_frac, frac_card, frac_card]
  simp [card]

namespace Balanced
variable {r s r' s' : TapeBits → Bool}

lemma prob_bit (hr : Balanced r) (i : Bool) : prob (fun w => r w = i) = 1 / 2 := by
  rw [hr.prob_eq, Nat.card_eq_fintype_card]
  simp

private lemma prob_off (hr : Balanced r) (hs : Balanced s) (i : Bool) :
    prob (fun w => r w = i ∧ ¬ s w = i) = prob (fun w => r w ≠ s w) / 2 := by
  have h := prob_split (fun w => r w = i) (fun w => s w = i)
  have k := prob_split (fun w => s w = i) (fun w => r w = i)
  rw [hr.prob_bit] at h
  rw [hs.prob_bit, prob_congr (fun _ => and_comm)] at k
  have e (w) : r w ≠ s w ↔ (r w = i ∧ ¬ s w = i) ∨ (s w = i ∧ ¬ r w = i) := by
    cases i <;> cases r w <;> cases s w <;> decide
  rw [prob_congr e, prob_or (fun _ h1 h2 => h2.2 h1.1)]
  linarith

lemma prob_joint_bit (hr : Balanced r) (hs : Balanced s) (i j : Bool) :
    prob (fun w => r w = i ∧ s w = j) =
    if i = j then 1 / 2 - prob (fun w => r w ≠ s w) / 2
    else prob (fun w => r w ≠ s w) / 2 := by
  split
  next h =>
    subst j
    rw [eq_sub_iff_add_eq, ← prob_off hr hs i, prob_split, hr.prob_bit]
  next h =>
    rw [← prob_off hr hs i]
    refine prob_congr fun w => and_congr Iff.rfl ?_
    cases i <;> cases j <;> cases s w <;> simp_all

lemma exists_gate_bit (hr : Balanced r) (hs : Balanced s)
    (hr' : Balanced r') (hs' : Balanced s')
    (h : prob (fun w => r w ≠ s w) = prob (fun w => r' w ≠ s' w)) :
    ∃ g : Gate, (∀ w, r (g w) = r' w) ∧ (∀ w, s (g w) = s' w) := by
  obtain ⟨g,hg⟩ := exists_gate_of_law (hr.isLocal.prod hs.isLocal)
    (hr'.isLocal.prod hs'.isLocal) (by
      rintro ⟨i,j⟩
      simp only [Prod.mk.injEq]
      rw [prob_joint_bit hr hs, prob_joint_bit hr' hs', h])
  exact ⟨g,fun w => congrArg Prod.fst (hg w), fun w => congrArg Prod.snd (hg w)⟩

private lemma off_to_prob {p : ℝ} (hr : Balanced r) (ls : Local s)
    (h : ∀ i, prob (fun w => r w = i ∧ s w ≠ i) = p / 2) :
    Balanced s ∧ prob (fun w => r w ≠ s w) = p := by
  have eq (i : Bool) : prob (fun w => s w = i) = 1 / 2 := by
    have e (w) : (s w = i ∧ ¬ r w = i) ↔ r w = !i ∧ s w ≠ !i := by
      cases i <;> cases r w <;> cases s w <;> decide
    rw [← prob_split _ (fun w => r w = i), prob_congr e, h,
      prob_congr (fun _ => and_comm), ← h i, prob_split, hr.prob_bit]
  have k : Balanced s := balanced_of_prob_constant ls fun i j => (eq i).trans (eq j).symm
  exact ⟨k, (div_left_inj' two_ne_zero).mp ((prob_off hr k false).symm.trans (h _))⟩

lemma exists_middle_bit (hr : Balanced r) (hs : Balanced s)
    {q : TapeBits → Prop} (lq : Local q) (hq : prob q ≤ 1 / 2)
    (h : prob (fun w => r w ≠ s w) ≤ 2 * prob q) :
    ∃ t, Balanced t ∧ prob (fun w => r w ≠ t w) = prob q ∧
      prob (fun w => s w ≠ t w) = prob q := by
  classical
  have carve (i : Bool) :=
    exists_prob_between ((hr.isLocal.prod hs.isLocal).map (fun z => z.1 = i ∧ ¬ z.2 = i))
      (hr.isLocal.map (· = i)) lq (fun _ => And.left)
      (by rw [prob_off hr hs]; linarith)
      (by rwa [hr.prob_bit])
  choose f lf lo hi pr using carve
  let c w := f (r w) w
  have lc : Local c := (hr.isLocal.prod (Local.pi lf)).map (fun z => z.2 z.1)
  have es (w) (hw : ¬ c w) : r w = s w :=
    Eq.symm (by_contra fun h => hw (lo (r w) w ⟨rfl,h⟩))
  have out (i : Bool) : prob (fun w => r w = i ∧ ¬ c w) = 1 / 2 - prob q := by
    have e (w) : (r w = i ∧ c w) ↔ f i w :=
      ⟨by rintro ⟨rfl,hw⟩; exact hw, fun h => ⟨hi i w h, by simpa [c, hi i w h]⟩⟩
    rw [eq_sub_iff_add_eq, add_comm, ← pr i, ← prob_congr e, prob_split, hr.prob_bit]
  obtain ⟨B,d⟩ := (hr.isLocal.prod hs.isLocal).prod lc
  have dr : DependsOn r B := d.map (fun z => z.1.1)
  have ds : DependsOn s B := d.map (fun z => z.1.2)
  have dc : DependsOn c B := d.map Prod.snd
  obtain ⟨u,du⟩ := hr.exists_reg_fresh B
  let t w := if c w then u w else r w
  have lt : Local t := (lc.prod (u.isLocal.prod hr.isLocal)).map
    (fun z => if z.1 then z.2.1 else z.2.2)
  have step (a : TapeBits → Bool) (ha : Balanced a) (da : DependsOn a B)
      (ea : ∀ w, ¬ c w → r w = a w) :
      Balanced t ∧ prob (fun w => a w ≠ t w) = prob q := by
    refine off_to_prob ha lt fun i => ?_
    have e (w) : (a w = i ∧ t w ≠ i) ↔ (u w ≠ i ∧ (a w = i ∧ c w)) := by
      by_cases hc : c w
      · simp [t, hc, and_comm]
      · simp [t, hc, ea w hc]
    rw [prob_congr e, prob_and_disjoint (u.isLocal.map (· ≠ i)) (u.dep.map (· ≠ i))
      ((da.prod dc).map (fun z => z.1 = i ∧ z.2)) (Finset.disjoint_coe.mpr du),
      prob_not, u.balanced.prob_bit]
    have e' (w) : (a w = i ∧ ¬ c w) ↔ (r w = i ∧ ¬ c w) := by
      by_cases hc : c w
      · simp [hc]
      · rw [ea w hc]
    have hh := prob_split (fun w => a w = i) c
    rw [ha.prob_bit, prob_congr e', out] at hh
    linarith
  obtain ⟨ht,prt⟩ := step r hr dr (fun _ _ => rfl)
  exact ⟨t,ht,prt,(step s hs ds es).2⟩

end Balanced
end OAI.NumberTheory.ShaFiniteness

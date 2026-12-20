/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096


namespace IntervalBudget

private theorem ordinary {I : Type*} (s : Finset I) (y w t : I → ℝ)
    (e a b : ℝ) (hab : a ≤ b + e)
    (first : ∀ i ∈ s, w i ≤ t i - a + e)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y j ≤ y i → w i ≤ t i - t j + e)
    (cap : ∀ i ∈ s, t i ≤ b + e) :
    ∑ i ∈ s, w i ≤ b - a + (s.card+1 : ℝ) * e := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; simp; linarith
    obtain ⟨j,jm,m⟩ := s.exists_min_image y h
    have sub := Finset.erase_ssubset jm
    have recu := ih _ sub (t j) (cap j jm)
      (by
        intro i l
        obtain ⟨ne,im⟩ := Finset.mem_erase.mp l
        exact pair i im j jm ne (m i im))
      (fun i l k n => pair i (sub.1 l) k (sub.1 n))
      (fun i l => cap i (sub.1 l))
    rw [←s.add_sum_erase w jm, ←Finset.card_erase_add_one jm, Nat.cast_add, Nat.cast_one]
    linarith only [recu,first j jm]

variable {I : Obj} [Testable I] {g G : Scale} {a b : ℝˢ}

omit [Testable I] in
private theorem hyper (s : HFinset I) (y w t : I ⟶ᵢ ℝˢ)
    (small : g.Mod (HFinset.card s)) (hab : a ≤ₐ[g.v] b)
    (first : ∀ i ∈ s, w i ≤ₐ[g.v] t i - a)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y j ≤ y i → w i ≤ₐ[g.v] t i - t j)
    (cap : ∀ i ∈ s, t i ≤ₐ[g.v] b) :
    hsumOn s w ≤ₐ[g.v] b - a := by
  let d : ℝˢ := (HFinset.card s : ℝˢ)+1
  have pd : 0 < d := by unfold d; standardize; positivity
  by_contra bad
  let c := hsumOn s w - (b - a)
  have cp : 0 < c ∧ ¬ g.Tiny c := by unfold c; trop only [bad]
  let e := c / d / 2
  have ep : 0 < e ∧ ¬ g.Tiny e := by unfold e d; unfold d at pd; trop only [pd,small,cp]
  have m : a ≤ b + e := by trop only [hab,ep]
  have f i (mi : i ∈ s) : w i ≤ t i - a + e := by trop only [first i mi,ep]
  have p i (mi : i ∈ s) j (mj : j ∈ s) (ne : i ≠ j) (l : y j ≤ y i) :
      w i ≤ t i - t j + e := by trop only [pair i mi j mj ne l,ep]
  have h i (mi : i ∈ s) : t i ≤ b + e := by trop only [cap i mi,ep]
  have q : hsumOn s w ≤ b - a + d * e := by
    unfold d
    standardize with m f p h
    rw [FMeasure.eval_count]
    exact ordinary s y w t _ _ _ m f p h
  have : c ≤ d * e := (sub_le_iff_le_add').mpr q
  have : c ≤ c/2 := this.trans_eq (by unfold e; field_simp)
  exact (half_lt_self cp.1).not_ge this

theorem residue (s : HFinset I) [G.Light s] (x y : I → ℝˢ) (w : I → G.R) (f : ℝˢ → G.R)
    (hab : a ≤ b) (small : g.Mod (HFinset.card s))
    (mono : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (f u).val ≤ₐ[g.v] (f v).val)
    (inside : ∀ i ∈ s, a ≤ x i ∧ x i < y i ∧ y i ≤ b)
    (gap : ∀ i ∈ s, (w i).val ≤ₐ[g.v] (f (y i)).val - (f (x i)).val)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≤ x j ∨ y j ≤ x i)
    (_lx : Legal x := by legal) (ly : Legal y := by legal)
    (lw : Legal w := by legal) (lf : Legal f := by legal) :
    (Scale.sumOn s w).val ≤ₐ[g.v] (f b).val - (f a).val := by
  obtain ⟨w',hw⟩ := lw.approxRes
  obtain ⟨y,rfl⟩ := ly.internal
  obtain ⟨t,ht⟩ := (show Legal (fun i => f (y i)) by legal).approxRes
  have app := Scale.sumOn_approx s (by legal) (fun i _ => hw i)
  let k := min g G
  have kg : k ≤ g := min_le_left ..
  have kG : k ≤ G := min_le_right ..
  have sm : k.Mod (HFinset.card s) := by
    rcases le_total g G with h|h
    · simpa [k,min_eq_left h] using small
    · simpa [k,min_eq_right h] using G.light_mod s
  have q : hsumOn s w' ≤ₐ[k.v] (f b).val - (f a).val := by
    apply hyper s y w' t sm
    · trop only [kg,mono a b le_rfl hab le_rfl]
    · intro i m
      obtain ⟨l,h,r⟩ := inside i m
      trop only [kg,kG,ht i,hw i,gap i m,mono _ _ le_rfl l (h.le.trans r)]
    · intro i m j n ne h
      have xy := (disj i m j n ne).resolve_left ((inside j n).2.1.trans_le h).not_ge
      trop only [kg,kG,ht i,ht j,hw i,gap i m,mono _ _
        ((inside j n).1.trans (inside j n).2.1.le) xy ((inside i m).2.1.le.trans (inside i m).2.2)]
    · intro i m
      trop only [kg,kG,ht i,mono _ _ ((inside i m).1.trans (inside i m).2.1.le) (inside i m).2.2 le_rfl]
  rcases le_total g G with h|h
  · have : g ≤ k := le_min le_rfl h
    trop only [this,h,q,app]
  · have l : G ≤ k := le_min h le_rfl
    have : Scale.sumOn s w ≤ f b - f a := by rtrop only [l,q,app]
    rtrop only [this]

end IntervalBudget
end OAI.NumberTheory.RankCircuits.Square

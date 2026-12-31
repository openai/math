module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Drawing tokens from a cell
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace Lane

open Finset

variable {l : Lane} {b j : ℕ} {x y z : Col → ℚ}

theorem mem_bar {t} :
    t ∈ l.bar b j x y ↔ ∃ c ∈ l.shape, ∃ i, (⌊x c*l.n.factorial⌋₊ ≤ i ∧ i < ⌊y c*l.n.factorial⌋₊) ∧
      l.step b j c i = t := by
  simp [bar]

theorem step_inj {c d i k} (e : l.step b j c i = l.step b j d k) : c = d ∧ i = k := by
  rcases c; rcases d; simp_all [step]

theorem bar_steps : (l.bar b j x y).Steps := by
  intro _ t
  obtain ⟨_,_,_,_,rfl⟩ := mem_bar.mp t
  exact ⟨_,rfl⟩

private theorem idx_le (l : Lane) (xy : x ≤ y) (c) :
    ⌊x c*l.n.factorial⌋₊ ≤ ⌊y c*l.n.factorial⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (xy c) (factorial_pos _).le)

theorem bar_disjoint {w} (yz : y ≤ z) : Disjoint (l.bar b j x y) (l.bar b j z w) :=
  disjoint_left.mpr fun _ a h => by
    obtain ⟨_,_,_,⟨_,hi⟩,rfl⟩ := mem_bar.mp a
    obtain ⟨_,_,_,⟨lo,_⟩,e⟩ := mem_bar.mp h
    obtain ⟨rfl,rfl⟩ := step_inj e
    exact (not_le.mpr hi) ((idx_le l yz _).trans lo)

theorem bar_empty : l.bar b j x x = ∅ := by
  ext; simp [bar]

theorem bar_union (xy : x ≤ y) (yz : y ≤ z) :
    l.bar b j x y ∪ l.bar b j y z = l.bar b j x z := by
  unfold bar
  rw [← biUnion_union]
  congr 1
  funext c
  rw [← image_union,Ico_union_Ico_eq_Ico (idx_le l xy _) (idx_le l yz _)]

theorem width_bar_at (xy : x ≤ y) (c) :
    (l.bar b j x y).width c =
      if c ∈ l.shape then ((⌊y c*l.n.factorial⌋₊ : ℚ)-⌊x c*l.n.factorial⌋₊)*mesh l.n else 0 := by
  unfold Tokens.width bar
  rw [sum_biUnion]
  · have aux (d) (r : Finset ℕ) :
        ∑ t ∈ r.image (l.step b j d), t.width c =
        if c = d then r.card * mesh l.n else 0 := by
      rw [sum_image (fun _ _ _ _ e => (step_inj e).2)]
      simp_rw [Token.width_of_step (t:=l.step b j d _) (k:=d.2) rfl]
      simp only [step,addr,Prod.mk.eta]
      split <;> simp
    simp_rw [aux, Nat.card_Ico, Nat.cast_sub (idx_le l xy _)]
    simp
  · intro c _ d _ ne
    exact disjoint_left.mpr fun _ a h => by
      obtain ⟨_,_,rfl⟩ := mem_image.mp a
      obtain ⟨_,_,e⟩ := mem_image.mp h
      exact ne (step_inj e).1.symm

theorem width_bar (p : 0 ≤ x) (xy : x ≤ y)
    (g : ∀ c, Aligned l.n (x c)) (h : ∀ c, Aligned l.n (y c)) (s : l.shape.supports (y-x)) :
    (l.bar b j x y).width = y-x := by
  ext c
  rw [width_bar_at xy]
  split
  · rw [sub_mul, (g c).floor (p c), (h c).floor (p.trans xy <| c)]
    rfl
  · exact (s c ‹_›).symm

theorem bar_fits {F : Face} (s : ∀ c, c.1 ∉ F.slots → x c = y c) :
    (l.bar b j x y).Fits F := by
  constructor
  · intro _ t
    obtain ⟨c,_,_,⟨lo,hi⟩,rfl⟩ := mem_bar.mp t
    change c.1 ∈ F.slots
    by_contra e
    rw [s c e] at lo
    exact not_le.mpr hi lo
  · exact fun _ t _ _ e => (bar_steps.unmarked _ t _ _ e).elim

theorem bar_subset (h : ∀ c, y c ≤ l.capacity b) : l.bar b j x y ⊆ l.cell b j := by
  intro _ t
  obtain ⟨c,cF,i,⟨-,hi⟩,rfl⟩ := mem_bar.mp t
  refine mem_cell_iff.mpr (.inl (.inl ⟨_,cF,_,lt_of_lt_of_le hi ?_,rfl⟩))
  simpa only [← Nat.cast_mul, Nat.floor_natCast] using Nat.floor_mono
    (mul_le_mul_of_nonneg_right (h c) (factorial_pos l.n).le)

variable {F : Face} {m : ℕ}

theorem dust_inj {s d i k} (e : l.dust b j s i = l.dust b j d k) : s = d ∧ i = k := by
  simp_all [dust]

private def fan (l : Lane) (b j : ℕ) (F : Face) (m : ℕ) : Tokens :=
  F.slots.biUnion fun s => (range m).image (l.dust b j s)

private theorem fan_width (c) :
    (fan l b j F m).width c =
      if c ∈ l.shape ∧ c.1 ∈ F.slots then -(m : ℚ) else 0 := by
  unfold fan Tokens.width
  rw [sum_biUnion]
  · have aux (s) : ∑ t ∈ (range m).image (l.dust b j s), t.width c =
        if c.1=s then (if c ∈ l.shape then -(m : ℚ) else 0) else 0 := by
      rw [sum_image (fun _ _ _ _ e => (dust_inj e).2)]
      by_cases h : c.1 = s
      · by_cases g : c ∈ l.shape <;> simp [Token.width,dust,Face.onSlots_singleton,h,g]
      · simp [Token.width,dust,h]
    simp_rw [aux]
    by_cases h : c.1 ∈ F.slots <;> simp [h]
  · intro s _ d _ ne
    exact disjoint_left.mpr fun _ a h => by
      obtain ⟨_,_,rfl⟩ := mem_image.mp a
      obtain ⟨_,_,e⟩ := mem_image.mp h
      exact ne (dust_inj e).1.symm

-- Compensation target need not supported on F, only larger shape restricted slots.
theorem ammo_spec (f : F ⊆ l.shape)
    (s : (l.shape.onSlots F.slots).supports x)
    (g : ∀ c, Aligned l.n (x c))
    (h : ∀ c, |x c| ≤ m)
    (k : m+m ≤ l.capacity b) :
    l.ammo b j F x ⊆ l.cell b j ∧ (l.ammo b j F x).Fits F ∧
      (l.ammo b j F x).Unmarked ∧ (l.ammo b j F x).width = x := by
  refine Classical.epsilon_spec (p:=fun A : Tokens =>
    A ⊆ l.cell b j ∧ A.Fits F ∧ A.Unmarked ∧ A.width = x) ?_
  let D := fan l b j F m
  let y := x-D.width
  have p : 0 ≤ y := by
    intro c
    simp only [Pi.zero_apply,y,Pi.sub_apply,D,fan_width]
    split
    · exact sub_nonneg.mpr (abs_le.mp (h c)).1
    · rw [s c (by rwa [Face.mem_onSlots])]
      simp
  have gy (c) : Aligned l.n (y c) := (g c).sub (by
    rw [show D = fan l b j F m from rfl,fan_width]
    split; exact (Aligned.natCast _ _).neg; exact .zero _)
  have sy : (l.shape.onSlots F.slots).supports (y-0) := by
    rw [sub_zero]
    apply s.sub
    intro c t
    rw [Face.mem_onSlots] at t
    exact (fan_width c).trans (ite_eq_right t)
  have by_ (c) : y c ≤ l.capacity b := by
    calc
      y c ≤ (m : ℚ) - (-m) := sub_le_sub (abs_le.mp (h c)).2 (by
        change -(m : ℚ) ≤ D.width c
        rw [show D = fan l b j F m from rfl,fan_width]
        split; exact le_rfl; simp)
      _ ≤ _ := by rw [sub_neg_eq_add]; exact_mod_cast k
  let P := l.bar b j 0 y
  have dmem {t} (ht : t ∈ D) : ∃ s ∈ F.slots, ∃ i < m, l.dust b j s i = t := by
    simpa [D,fan] using ht
  have dU : D.Unmarked := by
    intro _ t
    obtain ⟨_,_,_,_,rfl⟩ := dmem t
    simp [dust]
  have dF : D.Fits F := by
    refine ⟨?_,fun _ t _ _ e => (dU _ t _ _ e).elim⟩
    intro _ t
    obtain ⟨_,h,_,_,rfl⟩ := dmem t
    exact h
  refine ⟨P ∪ D,union_subset (bar_subset by_) ?_,Tokens.Fits.union (bar_fits ?_) dF,
    forall_mem_union.mpr ⟨bar_steps.unmarked,dU⟩,?_⟩
  · intro _ t
    obtain ⟨_,hs,_,hi,rfl⟩ := dmem t
    exact mem_cell_iff.mpr (.inl (.inr ⟨_,Face.slots_mono f hs,_,by omega,rfl⟩))
  · intro c h
    rw [sub_zero] at sy
    exact (sy c fun a => h (Face.mem_onSlots.mp a).2).symm
  · dsimp only [P]
    rw [Tokens.width_union,width_bar le_rfl p (fun _ => .zero _) gy
      (sy.mono (Face.onSlots_subset _ _)),sub_zero,show y = x-D.width from rfl,sub_add_cancel]
    exact disjoint_left.mpr fun _ a t => by
      obtain ⟨_,_,_,_,rfl⟩ := dmem t
      obtain ⟨_,e⟩ := bar_steps _ a
      cases e

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Supply

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Essential stock in a drawer

To dispense signed width up to design size we only need a prefix of
the drawer comparable to batch zero. Readdress that drawer's stock.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

open Supply Filter

open Finset

/-- The initial part of a drawer, including all its markers. -/
def mini (l : Lane) (b j : ℕ) :=
  l.makeCell b j (4 * (l.n + 1))

def readdress (b : ℕ) (t : Token) : Token :=
  {t with addr := {t.addr with batch := b}}

/-- Signed token supply in that part. -/
def load (l : Lane) (b j : ℕ) (F : Face) (x : Col → ℚ) : Tokens :=
  (l.ammo 0 j F x).image (readdress b)

section finite

variable {l : Lane} {b j : ℕ}

theorem mini_sub : mini l b j ⊆ l.cell b j := by
  have le : 4 * (l.n + 1) ≤ l.capacity b := by unfold Lane.capacity; omega
  exact union_subset_union (union_subset_union
    (biUnion_mono fun _ _ => image_subset_image (range_mono (Nat.mul_le_mul_right _ le)))
    (biUnion_mono fun _ _ => image_subset_image (range_mono le))) (by rfl)

theorem marker_sub {F : Face} (f : F ⊆ l.shape) (n : 0 < l.n) :
    (l.marker F b j).word ⊆ mini l b j := by
  intro _ t
  obtain ⟨_,i,rfl⟩ := Marker.mem_word.mp t
  exact mem_union_right _ (mem_biUnion.mpr ⟨_, f (Face.name_mem i),
    mem_union_left _ (mem_image_of_mem _ (mem_range.mpr n))⟩)

theorem bar_sub {x y : Col → ℚ} (h : ∀ c, y c ≤ (4*(l.n+1) : ℕ)) :
    l.bar b j x y ⊆ mini l b j := by
  intro _ t
  obtain ⟨c,w,i,⟨_,u⟩,rfl⟩ := Lane.mem_bar.mp t
  have ui : i < 4*(l.n+1)*l.n.factorial := by
    apply u.trans_le
    simpa only [← Nat.cast_mul, Nat.floor_natCast] using Nat.floor_mono
      (mul_le_mul_of_nonneg_right (h c) (factorial_pos l.n).le)
  exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
    ⟨_,w,mem_image_of_mem _ (mem_range.mpr ui)⟩))

private theorem readdress_zero :
    (l.cell 0 j).image (readdress b) = mini l b j := by
  have e : l.capacity 0 = 4 * (l.n + 1) := by simp [Lane.capacity, Lane.history]
  rw [Lane.cell,e]
  unfold mini Lane.makeCell
  simp only [image_union, biUnion_image, image_image]
  rfl

private theorem readdress_width {A : Tokens} (w : A ⊆ l.cell 0 j) :
    Tokens.width (A.image (readdress b)) = A.width := by
  have rb : Set.InjOn (readdress b) (↑A : Set Token) := by
    have e (t : Token) (a : t ∈ A) : readdress 0 (readdress b t) = t := by
      have := Lane.cell_addr (w a)
      cases t
      cases this
      rfl
    intro t a u c p
    rw [← e t a, ← e u c, p]
  funext c
  unfold Tokens.width
  rw [sum_image rb]
  rfl

theorem load_here {F : Face} {x}
    (f : F ⊆ l.shape)
    (s : (l.shape.onSlots F.slots).supports x)
    (g : ∀ c, Aligned l.n (x c))
    (h : ∀ c, |x c| ≤ l.n) :
    let A := load l b j F x
    A ⊆ mini l b j ∧ A.Fits F ∧ A.Unmarked ∧ A.width = x := by
  obtain ⟨e,v,u,w⟩ := Lane.ammo_spec (b:=0) (j:=j) f s g h (by unfold Lane.capacity; omega)
  rw [← readdress_zero]
  exact ⟨image_subset_image e,
    ⟨forall_mem_image.mpr fun a t => v.1 a t,
      forall_mem_image.mpr fun a t => v.2 a t⟩,
    forall_mem_image.mpr (fun a t => u a t),
    (readdress_width e).trans w⟩

end finite

variable {I : Type} {U : UFrame I} {K : I → Kit}
    {F : Face} {l : I → Lane} {r : I → Set ℕ} {b j : I → ℕ}

theorem load_spec (d : Drawer U K F l r b j) {y} (w : Wallet U F l y) :
    let X i := load (l i) (b i) (j i) F (y i)
    Usage U K F r X ∧
      ∀ᶠ i in U.f, X i ⊆ mini (l i) (b i) (j i) ∧ (X i).Unmarked ∧ (X i).width = y i := by
  intro X
  have h : ∀ᶠ i in U.f, X i ⊆ mini (l i) (b i) (j i) ∧ (X i).Fits F ∧ (X i).Unmarked ∧
      (X i).width = y i := by
    filter_upwards [d.lane,w.current,w.grid,w.bound] with _ p s g t
    exact load_here p.2 (s.mono fun _ h =>
      Face.mem_onSlots.mpr ⟨p.2 h,Face.slot_mem h⟩) g t
  exact ⟨d.usage (h.mono fun _ h => h.1.trans mini_sub) (h.mono fun _ h => h.2.1)
    (h.mono fun _ h => h.2.2.1.regular),h.mono fun _ h => ⟨h.1,h.2.2⟩⟩

theorem marker_mini (d : Drawer U K F l r b j) (g : Growing U l) :
    ∀ᶠ i in U.f, ((l i).marker F (b i) (j i)).word ⊆ mini (l i) (b i) (j i) := by
  filter_upwards [d.lane,g.eventually (eventually_gt_atTop 0)] with _ p e
  exact marker_sub p.2 e

theorem bar_mini (b j : I → ℕ) (x : I → Col → ℚ) {y} (w : Wallet U F l y) :
    ∀ᶠ i in U.f, (l i).bar (b i) (j i) (x i) (y i) ⊆ mini (l i) (b i) (j i) := by
  filter_upwards [w.bound] with _ h
  exact bar_sub fun c =>
    (le_abs_self _).trans ((h c).trans (Nat.cast_le.mpr (by omega)))

end OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

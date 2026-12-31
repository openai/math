module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process.Clip

/-!
# Restrictions of a two-tier expansion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process

open Matrix
variable {d : ℕ} {ι κ : Type} {A : StarSubalgebra ℝ (Mat d)}

lemma copies_ext {c : ι → ℕ} {x y : Copies c} (h : x.1 = y.1)
    (he : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  cases h
  exact congrArg (Sigma.mk _) (Fin.ext he)

abbrev Slots (p : ι → Bool) (n : ℕ) := Copies (counts p n)
def slotEmb (p : ι → Bool) (n : ℕ) (e : κ ↪ ι) : Slots (p ∘ e) n ↪ Slots p n :=
  ⟨fun x => ⟨e x.1,x.2⟩, fun _ _ h =>
    copies_ext (e.injective (congrArg Sigma.fst h)) (congrArg (fun z => z.2.val) h)⟩

lemma range_slotEmb (p : ι → Bool) (n : ℕ) (e : κ ↪ ι) (x) :
    x ∈ Set.range (slotEmb p n e) ↔ x.1 ∈ Set.range e := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩
  · obtain ⟨i,s⟩ := x
    rintro ⟨j,h⟩; cases h
    exact ⟨⟨j,s⟩,rfl⟩

private lemma slot_buds (p : ι → Bool) (n : ℕ) (e : κ ↪ ι) (D : Sq d ι) :
    (buds (counts p n) D).submatrix (slotEmb p n e) (slotEmb p n e) =
      buds (counts (p ∘ e) n) (D.submatrix e e) := by
  classical
  ext i j : 1
  simp only [buds, submatrix_apply, Matrix.add_apply, of_apply, Matrix.sub_apply, one_apply]
  congr 1
  · refine if_congr ?_ rfl rfl
    exact (slotEmb p n e).injective.eq_iff
  · congr 2
    refine if_congr ?_ rfl rfl
    exact e.injective.eq_iff

private lemma slot_leaves (p : ι → Bool) (n : ℕ) (e : κ ↪ ι) (D : Sq d ι) (a : ℝ) :
    (leaves a (counts p n) D).submatrix (slotEmb p n e) (slotEmb p n e) =
      leaves a (counts (p ∘ e) n) (D.submatrix e e) := by
  classical
  ext i j : 1
  simp only [leaves, base, submatrix_apply, Matrix.add_apply, of_apply, Matrix.sub_apply, one_apply,
    diagonal_apply]
  congr 1
  · split_ifs with h hh hh
    · rfl
    · exact (hh ((slotEmb p n e).injective h)).elim
    · exact (h (congrArg _ hh)).elim
    · rfl
  · congr 2
    refine if_congr ?_ rfl rfl
    exact e.injective.eq_iff

private lemma herm_leaves {D : Sq d ι} (h : Herm A D) (a : ℝ) (c) :
    Herm A (leaves a c D) := by
  classical
  have hb : (base a (Copies c) : Sq d _) = (1/a) • 1 :=
    Matrix.ext fun i j => by simp [base, diagVal, diagonal_apply, one_apply, smul_ite]
  rw [leaves,hb]
  refine (Herm.one.smul _).add ⟨IsHermitian.ext fun i j => ?_,
    fun i j => A.smul_mem ((h.sub .one).2 _ _) _⟩
  rw [of_apply, of_apply, star_smul, (h.sub .one).1.apply, star_trivial, mul_comm]

/-- Two-tier system with specified target T after core elimination. -/
structure Corps (A : StarSubalgebra ℝ (Mat d)) (T : Sq d ι) (b : ι → Bool) (N : ℕ) where
  R : Type
  C : Type
  [fr : Fintype R]
  [fc : Fintype C]
  D : Sq d R
  p : R → Bool
  u : Slots b N → R
  v : C → R
  bij : Function.Bijective (Sum.elim u v)
  pu : ∀ x, p (u x) = !(b x.1)
  pv : ∀ y, p (v y) = true
  herm : Herm A D
  pos : Pos (D.submatrix v v)
  target : residual D u v = buds (counts b N) T

attribute [instance] Corps.fr Corps.fc

namespace Corps
variable {T : Sq d ι} {b : ι → Bool} {N : ℕ} (G : Corps A T b N)

abbrev core := G.D.submatrix G.v G.v
abbrev Fringe := Slots G.p
abbrev field (a : ℝ) (n) := leaves a (counts G.p n) G.D

lemma herm_field (a : ℝ) (n) : Herm A (G.field a n) :=
  herm_leaves G.herm _ _

def Hits {n} (i : ι) (x : G.Fringe n) : Prop :=
  ∃ j, x.1 = G.u ⟨i,j⟩

lemma inj : Function.Injective G.u :=
  fun _ _ h => Sum.inl.inj (G.bij.1 h)

lemma unique {i j : ι} {n} {x : G.Fringe n} (hi : G.Hits i x) (hj : G.Hits j x) : i = j := by
  obtain ⟨_,hi⟩ := hi; obtain ⟨_,hj⟩ := hj
  exact congrArg Sigma.fst (G.inj (hi.symm.trans hj))

lemma apart (x y) : G.u x ≠ G.v y := by
  intro h
  cases G.bij.1 (a₁ := .inl x) (a₂ := .inr y) h

variable (e : κ ↪ ι)

def subRows : Slots (b ∘ e) N ⊕ G.C ↪ G.R :=
  (Function.Embedding.sumMap (slotEmb b N e) (.refl _)).trans ⟨_, G.bij.1⟩

variable [Fintype κ]

def slice : Corps A (T.submatrix e e) (b ∘ e) N where
  R := Slots (b ∘ e) N ⊕ G.C
  C := G.C
  D := G.D.submatrix (G.subRows e) (G.subRows e)
  p := G.p ∘ G.subRows e
  u := Sum.inl
  v := Sum.inr
  bij := by rw [Sum.elim_inl_inr]; exact Function.bijective_id
  pu x := G.pu (slotEmb b N e x)
  pv := G.pv
  herm := G.herm.submatrix _
  pos := G.pos
  target := by rw [← slot_buds, ← G.target]; rfl

def past (n) : (G.slice e).Fringe n ↪ G.Fringe n :=
  slotEmb G.p n (G.subRows e)

lemma past_field (a : ℝ) (n) :
    (G.field a n).submatrix (G.past e n) (G.past e n) = (G.slice e).field a n :=
  slot_leaves G.p n (G.subRows e) _ _

lemma hits_past {n} (i : κ) (x) :
    G.Hits (e i) (G.past e n x) ↔ (G.slice e).Hits i x :=
  ⟨fun ⟨j,h⟩ => ⟨j,(G.subRows e).injective h⟩,
   fun ⟨j,h⟩ => ⟨j,congrArg (G.subRows e) h⟩⟩

lemma range_past {n} (x : G.Fringe n) :
    x ∈ Set.range (G.past e n) ↔ ∀ i, G.Hits i x → i ∈ Set.range e := by
  refine (range_slotEmb G.p n (G.subRows e) x).trans ?_
  constructor
  · rintro ⟨(y|y),he⟩ i ⟨j,h⟩
    · exact ⟨y.1, congrArg Sigma.fst (G.inj (a₁ := slotEmb b N e y) (he.trans h))⟩
    · exact (G.apart _ y (he.trans h).symm).elim
  · intro h
    obtain ⟨(⟨i,j⟩|y),he⟩ := G.bij.2 x.1
    · obtain ⟨i,rfl⟩ := h i ⟨j,he.symm⟩
      exact ⟨.inl ⟨i,j⟩,he⟩
    · exact ⟨.inr y,he⟩

end Corps
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process

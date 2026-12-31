module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

/-! # Generator bound on a system -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- Spanned by r elements. -/
def Spanned (X : System k R) (r : ℕ) : Prop :=
  ∃ v : Fin r → R, Submodule.span k (Set.range v) = X.sub

variable {X Y : System k R} {r t : ℕ} {ι : Type*} [Fintype ι]

lemma spanned_of_tuple (v : ι → R) (h : Submodule.span k (Set.range v) = X.sub) :
    X.Spanned (Fintype.card ι) := by
  refine ⟨v ∘ (Fintype.equivFin ι).symm, ?_⟩
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, h]

lemma spanned_tuple (v : ι → R) (h) :
    (of_tuple k v h).Spanned (Fintype.card ι) := spanned_of_tuple v rfl

lemma spanned_one_of (x : R) (h : X.sub = k ∙ x) : X.Spanned 1 := by
  refine ⟨fun _ => x, ?_⟩
  rw [Set.range_const, h]

lemma spanned_two_of (x y : R) (h : X.sub = Submodule.span k {x, y}) :
    X.Spanned 2 := by
  simpa only [Fintype.card_bool] using spanned_of_tuple
    (fun b : Bool => if b then x else y)
    (show Submodule.span k _ = X.sub from by
      simp [h, Set.pair_comm])

lemma spanned_single (u : Rˣ) : (single k u).Spanned 1 := spanned_one_of u rfl

lemma spanned_one : (1 : System k R).Spanned 1 := by simpa using spanned_single (k := k) (1 : Rˣ)

lemma spanned_pencil (x : R) : (pencil k x).Spanned 2 := spanned_two_of 1 x rfl

lemma Spanned.sup (hx : X.Spanned r) (hy : Y.Spanned t) : (X ⊔ Y).Spanned (r + t) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  rw [show r + t = Fintype.card (Fin r ⊕ Fin t) by simp]
  apply spanned_of_tuple (Sum.elim x y)
  rw [Set.Sum.elim_range, Submodule.span_union, hx, hy, sub_sup]

open scoped Pointwise in
lemma Spanned.mul (hx : X.Spanned r) (hy : Y.Spanned t) : (X * Y).Spanned (r * t) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  rw [show r * t = Fintype.card (Fin r × Fin t) by simp]
  apply spanned_of_tuple (fun a => x a.1 * y a.2)
  rw [sub_mul, ← hx, ← hy, Submodule.span_mul_span]
  congr 1
  ext
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact Set.mul_mem_mul (Set.mem_range_self _) (Set.mem_range_self _)
  · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    exact ⟨(i,j), rfl⟩

lemma Spanned.map {S : Type} [CommRing S] [Algebra k S] (hx : X.Spanned r) (f : R →ₐ[k] S) :
    (X.map f).Spanned r := by
  obtain ⟨x, hx⟩ := hx
  exact ⟨f.toLinearMap ∘ x, by
    rw [Set.range_comp, sub_map, ← hx, Submodule.map_span]⟩

lemma Spanned.mono (hx : X.Spanned r) (h : r ≤ t) : X.Spanned t := by
  induction t, h using Nat.le_induction with
  | base => exact hx
  | succ t _ ih =>
    obtain ⟨x,hx⟩ := ih
    rw [show t+1 = Fintype.card (Fin t ⊕ Unit) by simp]
    apply spanned_of_tuple (Sum.elim x fun _ => 0)
    rw [Set.Sum.elim_range, Set.range_const, Submodule.span_union, hx]
    simp

lemma exists_spanned (X : System k R) : ∃ r > 0, X.Spanned r := by
  obtain ⟨r,hr⟩ := X.exists_fin
  exact ⟨r+1, Nat.succ_pos _, Spanned.mono hr (Nat.le_succ _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

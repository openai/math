module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# Leaks of a p-adic tile

Finite estimates underpinning both directions. In residue coordinates a
tile is a section, contained in a small union of translates of W - W for
an additive box W.

Given low reading (kept seed), there is a hidden tile-scale digit r.
Then the high reading is of the form hi(z + (1 + c) rep(r)), with z determined
by the kept seed.
* If W has little expansion under adjoining cW, we predict by hi(z);
  residual values from a list of small entropy.
* If there is a large set of hidden digits where this high reading is
  constant, then W + cW has little expansion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block

open Set
open scoped Pointwise

variable {p b f : ℕ} [NeZero p]

namespace Section

theorem exists_cover {W : Set (D p (b + f))} (hw : W.Nonempty) {k : ℝ}
    (hk : (p : ℝ) ^ b ≤ k * (lo b f '' W).ncard) :
    ∃ (S : Section p b f) (F : Set (D p (b + f))),
      F.ncard ≤ k ∧ ∀ x, S.rep x ∈ F + (W - W) := by
  obtain ⟨U, _, hu, cover, _⟩ := ruzsa_covering_add (finite_univ (α := D p b))
    (toFinite _) (hw.image (lo b f)) (K := k) (by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      refine le_trans ?_ hk
      have h := ncard_le_ncard (subset_univ (univ + (lo b f '' W)))
      rw [ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h
      exact_mod_cast h)
  obtain ⟨S⟩ := (inferInstance : Nonempty (Section p b f))
  let F := S.rep '' U
  have h x : ∃ y ∈ F + (W - W), lo b f y = x := by
    obtain ⟨u, hu, _, ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ := cover (mem_univ x)
    exact ⟨S.rep u + (v - w), add_mem_add (mem_image_of_mem _ hu) (sub_mem_sub hv hw),
      by rw [map_add, map_sub, S.lo_rep]⟩
  choose y hy ey using h
  rw [Nat.card_coe_set_eq] at hu
  exact ⟨⟨y, ey⟩, F, (Nat.cast_le.mpr (ncard_image_le U.toFinite)).trans hu, hy⟩

variable (S : Section p b f) {F V : Set (D p (b + f))}

def view (c z : D p (b + f)) (r : D p b) : D p f :=
  S.hi (z + (1 + c) * S.rep r)

def errors (c : D p (b + f)) : Set (D p f) :=
  {e | ∃ z r, S.view c z r - S.hi z = e}

private theorem error_rep (c z : D p (b + f)) (r : D p b) :
    ∃ i j, up b (S.view c z r - S.hi z) =
      (1 + c) * S.rep r + (S.rep i - S.rep j) := by
  let x := z + (1 + c) * S.rep r
  refine ⟨lo b f z, lo b f x, ?_⟩
  rw [map_sub, view]
  have h y : up b (S.hi y) = y - S.rep (lo b f y) :=
    eq_sub_iff_add_eq'.mpr (S.rep_up y)
  rw [h, h]
  dsimp only [x]
  ring

theorem errors_bound (c : D p (b + f)) (cover : ∀ x, S.rep x ∈ F + V) :
    p ^ b * (S.errors c).ncard ≤
      F.ncard ^ 4 * (((V + V) + (V - V)) + ((c * ·) '' V)).ncard := by
  have cf : ((F ×ˢ F) ×ˢ (F ×ˢ F)).ncard = F.ncard ^ 4 := by
    simp only [ncard_prod]; ring
  rw [← cf, ← ncard_prod, ← show (univ : Set (D p b)).ncard = p ^ b by
    rw [ncard_univ, Nat.card_eq_fintype_card, ZMod.card], ← ncard_prod]
  let sum := fun (((a, r), (i, j)), z) => a + ((1 + c) * r + (i - j)) + z
  refine le_trans ?_ (ncard_image_le (f := sum))
  apply ncard_le_ncard_of_injOn S.merge _ (S.merge.injective.injOn)
  rintro ⟨x, _⟩ ⟨-, z, r, rfl⟩
  obtain ⟨i, j, hij⟩ := S.error_rep c z r
  obtain ⟨a, ha, w, hw, ex⟩ := cover x
  obtain ⟨b', hb, y, hy, er⟩ := cover r
  obtain ⟨s, hs, u, hu, ei⟩ := cover i
  obtain ⟨t, ht, v, hv, ej⟩ := cover j
  refine ⟨(((a, b'), (s, t)), w + y + (u - v) + c * y),
    ⟨⟨⟨ha, hb⟩, hs, ht⟩, add_mem_add (add_mem_add (add_mem_add hw hy) (sub_mem_sub hu hv))
      ⟨_, hy, rfl⟩⟩, ?_⟩
  dsimp only [sum, merge_apply]
  rw [hij, ← ex, ← er, ← ei, ← ej]
  ring

def hits (c z : D p (b + f)) (t : D p f) : Set (D p b) :=
  {r | S.view c z r = t}

theorem hits_bound (W : Set (D p (b + f))) (zero : 0 ∈ W)
    (c z : D p (b + f)) (t : D p f) (cover : ∀ x, S.rep x ∈ F + V) :
    (W + ((c * ·) '' W)).ncard * (S.hits c z t).ncard ≤
      (F.ncard * (V + (W - W)).ncard) ^ 2 := by
  have h (x) (hx : x ∈ W + ((c * ·) '' W)) : ∃ v ∈ W, ∃ u ∈ W, u + c * v = x := by
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := hx
    exact ⟨_, hv, _, hu, rfl⟩
  choose! v hv wit using h
  rw [← ncard_prod, ← ncard_prod, pow_two, ← ncard_prod]
  let decode := fun ((a, i), (b', j)) =>
    let x := z + (1 + c) * (a + i) - (b' + j) - up b t
    (x, lo b f (a + i - v x))
  refine le_trans (ncard_le_ncard ?_) (ncard_image_le (f := decode))
  rintro ⟨x, r⟩ ⟨hx, hr⟩
  obtain ⟨u, hu, he⟩ := wit x hx
  let y := z + (1 + c) * S.rep r
  obtain ⟨a, ha, i, hi, ea⟩ := cover r
  obtain ⟨b', hb, j, hj, eb⟩ := cover (lo b f y)
  have ht : S.rep (lo b f y) + up b t = y := by
    rw [← show S.hi y = t from hr, S.rep_up]
  refine ⟨((a, i + (v x - 0)), (b', j + (v x - u))),
    ⟨⟨ha, add_mem_add hi (sub_mem_sub (hv x hx) zero)⟩,
      hb, add_mem_add hj (sub_mem_sub (hv x hx) hu)⟩, ?_⟩
  dsimp only [decode] at ea eb ⊢
  rw [← add_assoc a, ← add_assoc b', ea, eb, sub_zero]
  have eq : z + (1 + c) * (S.rep r + v x) - (S.rep (lo b f y) + (v x - u)) - up b t = x := by
    rw [mul_add, ← add_assoc, ← show y = z + (1 + c) * S.rep r from rfl]
    exact Eq.trans (by rw [show up b t = _ from eq_sub_iff_add_eq'.mpr ht]; ring) he
  rw [eq, add_sub_cancel_right, S.lo_rep]

end Section
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block

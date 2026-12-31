module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.State
import Mathlib.Tactic.Linarith

/-!
# Ordinary heat, and lifting heat to states
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Function

namespace Heat

open Combinatorics.Langlands

section
variable {L : Type*} [PartialOrder L] [BoundedOrder L] (H : Heat L)

def upHom : BoundedOrderHom L L :=
  ⟨⟨H.up, H.up_mono⟩, H.up_top, H.up_bot⟩

def downHom : BoundedOrderHom L L :=
  ⟨⟨H.down, H.down_mono⟩, H.down_top, H.down_bot⟩

def states : Heat (State L) where
  up F := F.map H.upHom
  down F := F.map H.downHom
  gc _ _ := forall_congr' fun _ => H.gc _ _
  le_up _ _ := H.le_up _

@[simp] lemma states_up_apply (F) (i) : H.states.up F i = H.up (F i) := rfl
@[simp] lemma states_down_apply (F) (i) : H.states.down F i = H.down (F i) := rfl

lemma stable_apply (i : ℤ) : H.states.Stable H (fun F x => F i = x) where
  up h := congrArg _ h
  down h := congrArg _ h

@[simp] lemma states_up_iter_apply (n) (F : State L) (i) :
    H.states.up^[n] F i = H.up^[n] (F i) :=
  (H.stable_apply i).up_iter n rfl

@[simp] lemma states_down_iter_apply (n) (F : State L) (i) :
    H.states.down^[n] F i = H.down^[n] (F i) :=
  (H.stable_apply i).down_iter n rfl

@[simp] lemma states_run_apply (w) (F : State L) (i) :
    H.states.run w F i = H.run w (F i) :=
  (H.stable_apply i).run w rfl

@[simp] lemma states_base_apply (w) (F : State L) (i) :
    H.states.base w F i = H.base w (F i) :=
  (H.stable_apply i).base w rfl

@[simp] lemma states_slab_apply (w j) (F : State L) (i) :
    H.states.slab w j F i = H.slab w j (F i) :=
  (H.stable_apply i).slab w j rfl

lemma up_shift (F : State L) (c) : H.states.up (F.shift c) = (H.states.up F).shift c := rfl
lemma down_shift (F : State L) (c) : H.states.down (F.shift c) = (H.states.down F).shift c := rfl

lemma up_iter_shift (n) (F : State L) (c) :
    H.states.up^[n] (F.shift c) = (H.states.up^[n] F).shift c := by ext; simp

lemma down_iter_shift (n) (F : State L) (c) :
    H.states.down^[n] (F.shift c) = (H.states.down^[n] F).shift c := by ext; simp

lemma run_shift (w) (F : State L) (c) :
    H.states.run w (F.shift c) = (H.states.run w F).shift c := by ext; simp

lemma base_shift (w) (F : State L) (c) :
    H.states.base w (F.shift c) = (H.states.base w F).shift c := by ext; simp

lemma slab_shift (w j) (F : State L) (c) :
    H.states.slab w j (F.shift c) = (H.states.slab w j F).shift c := by ext; simp

namespace Active

variable {H} {ρ v : L → ℝ} (h : H.Active ρ v)
include h

lemma bot : v ⊥ = 0 := le_antisymm (by simpa using h.le_up ⊥) (h.nonneg _)
lemma top : v ⊤ = 0 := le_antisymm (by simpa using h.le_up ⊤) (h.nonneg _)

lemma tr (F : State L) : F.tr v = ∑ᶠ i, v (F i) := F.tr_eq v h.bot h.top

lemma states : H.states.Active (fun F => F.tr ρ) (fun F => F.tr v) where
  nonneg F := by rw [h.tr]; exact finsum_nonneg fun _ => h.nonneg _
  up F := by
    rw [State.tr_sub, h.tr]
    exact finsum_le_finsum ((H.states.up F).finite_sub ..)
      (F.finite v h.bot h.top) fun _ => h.up _
  down F := by
    rw [State.tr_sub, h.tr]
    exact finsum_le_finsum (F.finite_sub ..)
      (F.finite v h.bot h.top) fun _ => h.down _
  le_up F := by
    rw [State.tr_sub, h.tr]
    exact finsum_le_finsum ((H.states.up F).finite v h.bot h.top)
      ((H.states.up F).finite_sub ..) fun _ => h.le_up _
  le_down F := by
    rw [State.tr_sub, h.tr]
    exact finsum_le_finsum ((H.states.down F).finite v h.bot h.top)
      (F.finite_sub ..) fun _ => h.le_down _
end Active
end

variable {L : Type*} [Lattice L] (S : L ≃o L) (ρ : RankFn L)

/-- Ordinary heat: dilation and erosion. -/
def ord : Heat L where
  up x := x ⊔ S x
  down x := x ⊓ S.symm x
  gc x y := by simp [S.le_symm_apply]
  le_up _ := le_sup_left

lemma ord_up (x) : (ord S).up x = x ⊔ S x := rfl
lemma ord_down (x) : (ord S).down x = x ⊓ S.symm x := rfl

/-- One-step rank increment. -/
def boundary (x : L) : ℝ := ρ ((ord S).up x) - ρ x

section
variable {S ρ} (h : ∀ x, ρ (S x) = ρ x)
include h

lemma boundary_down (x) : boundary S ρ x = ρ x - ρ ((ord S).down x) := by
  have := h ((ord S).down x)
  rw [ord_down, S.map_inf, S.apply_symm_apply, inf_comm] at this
  rw [boundary, ord_up, ord_down]
  linarith [ρ.modular x (S x), h x]

lemma ord_active : (ord S).Active ρ (boundary S ρ) where
  nonneg x := sub_nonneg.mpr (ρ.monotone ((ord S).le_up x))
  up _ := le_rfl
  down x := (boundary_down h x).ge
  le_up x := by
    rw [boundary_down h]
    exact sub_le_sub le_rfl (ρ.monotone ((ord S).gc.le_u_l x))
  le_down x := sub_le_sub (ρ.monotone ((ord S).gc.l_u_le x)) le_rfl

lemma ord_moves (x) :
    Moves (fun w => ρ ((ord S).run w x)) (fun w => boundary S ρ ((ord S).run w x)) :=
  (ord_active h).moves (fun _ => rfl) (fun x => (boundary_down h x).symm) x

variable [BoundedOrder L]

lemma tr_boundary (F : State L) :
    F.tr (boundary S ρ) = ((ord S).states.up F).tr ρ - F.tr ρ := by
  rw [(ord_active h).tr, State.tr_sub]; rfl

lemma tr_boundary_down (F : State L) :
    F.tr (boundary S ρ) = F.tr ρ - ((ord S).states.down F).tr ρ := by
  rw [(ord_active h).tr, State.tr_sub]
  exact finsum_congr fun _ => boundary_down h _

lemma ord_states_moves (F : State L) :
    Moves (fun w => ((ord S).states.run w F).tr ρ)
      (fun w => ((ord S).states.run w F).tr (boundary S ρ)) :=
  (ord_active h).states.moves (fun G => (tr_boundary h G).symm)
    (fun G => (tr_boundary_down h G).symm) F

omit h in
lemma ord_states (S : L ≃o L) : (ord S).states = ord (State.liftIso S) := rfl

end

lemma ord_iter_le (n : ℕ) (x y) :
    (ord S).up^[n] x ≤ y ↔ ∀ k ≤ n, S^[k] x ≤ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ord_up, sup_le_iff, ← S.le_symm_apply, ih, ih]
    constructor
    · rintro ⟨h₁,h₂⟩ (_|k) hk
      · exact h₁ _ (Nat.zero_le _)
      · rw [iterate_succ_apply', ← S.le_symm_apply]
        exact h₂ _ (by omega)
    · intro h
      refine ⟨fun k hk => h k (by omega), ?_⟩
      intro k hk
      rw [S.le_symm_apply, ← iterate_succ_apply' S]
      exact h _ (by omega)

lemma pow_le_ord {k n : ℕ} (h : k ≤ n) (x) : S^[k] x ≤ (ord S).up^[n] x :=
  (ord_iter_le ..).mp le_rfl k h

/-- Two-translate formula for a block after warmup by one block. -/
lemma ord_block (n : ℕ) {x} (h : ∃ y, (ord S).up^[n] y = x) :
    (ord S).up^[n] x = x ⊔ S^[n] x := by
  apply le_antisymm _ (sup_le ((ord S).le_up_iter _ _) (pow_le_ord S le_rfl x))
  obtain ⟨y,rfl⟩ := h
  rw [← iterate_add_apply, ord_iter_le]
  intro k hk
  by_cases hk' : k ≤ n
  · exact (pow_le_ord S hk' y).trans le_sup_left
  · rw [show k = n+(k-n) by omega, iterate_add_apply]
    exact (S.monotone.iterate n (pow_le_ord S (by omega) y)).trans le_sup_right

lemma stable_map {X Y : Type*} [PartialOrder X] [PartialOrder Y] {H : Heat X} {J : Heat Y}
    {f : X → Y} (hm : Monotone f) (hu : ∀ x, f (H.up x) = J.up (f x)) :
    H.Stable J (fun x y => f x ≤ y) where
  up h := by rw [hu]; exact J.up_mono h
  down {x y} h := by rw [← J.gc, ← hu]; exact (hm (H.gc.l_u_le x)).trans h

lemma Stable.states {X Y : Type*} [PartialOrder X] [BoundedOrder X]
    [PartialOrder Y] [BoundedOrder Y] {H : Heat X} {J : Heat Y}
    {R : X → Y → Prop} (h : H.Stable J R) (c : ℤ) :
    H.states.Stable J.states (fun F G => ∀ i, R (F i) (G (i+c))) where
  up h' i := h.up (h' i)
  down h' i := h.down (h' i)

lemma ord_stable {M : Type*} [Lattice M] (T : M ≃o M) {f : L → M}
    (hm : Monotone f) (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (he : ∀ x, f (S x) = T (f x)) :
    (ord S).Stable (ord T) (fun x y => f x ≤ y) := by
  apply stable_map hm
  intro x
  rw [ord_up,ord_up,hs,he]

end Heat
end OAI.NumberTheory.Langlands.LatticeModifications.Walk

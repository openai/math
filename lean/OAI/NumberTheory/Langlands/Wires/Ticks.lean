module

public import OAI.NumberTheory.Langlands.Wires.Running.Active
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Building an active system from fixed-window data

Operations on all widths that respect through matrices, with common witness
for the "inner" property of moves. With countable directedness of tiny
regions, this gives a running structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Wires
open scoped Ac
universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]

/-- Two matrices agree if their coefficients agree cofinally. -/
theorem coeff_ext_cofinal (W : Wires N C) {X Y : N} {f g : W.Mat X Y}
    (h : ∀ d : ℝ, ∃ e ≥ d, W.coeff f e = W.coeff g e) : f = g := by
  apply W.coeff_ext
  intro d
  obtain ⟨e, he, heq⟩ := h d
  apply (W.down_epic he X).cancel.mp
  rw [← W.coeff_down, ← W.coeff_down, heq]

theorem coeff_ext_nat (W : Wires N C) {X Y : N} {f g : W.Mat X Y}
    (h : ∀ n : ℕ, W.coeff f n = W.coeff g n) : f = g :=
  W.coeff_ext_cofinal fun d => let ⟨n, hn⟩ := exists_nat_gt d; ⟨_, hn.le, h n⟩

variable [Tensor N]

structure Ticks (W : Wires N C) (S : Store) where
  activeAt (d : ℝ) : Active (W.eval d)
  storedAt (d : ℝ) : Stored S (activeAt d)
  rank_unit : W.rank (tUnit N) = 1
  rank_tensor (X Y : N) : W.rank (X ⊗ₒ Y) = W.rank X * W.rank Y
  rk_wr {d : ℝ} {X Y : N} (f : Mor (W.eval d X) (W.eval d Y)) (Z : N) :
    (len C).rk ((activeAt d).wr f Z) = (len C).rk f * W.rank Z
  wr_ok {X Y : N} (f : W.Mat X Y) (Z : N) :
    W.Compatible fun d => (activeAt d).wr (W.coeff f d) Z
  move_ok (m : S.Move) {X Y : N} (f : W.Mat X Y) :
    W.Compatible fun d => (storedAt d).move m (W.coeff f d)

namespace Ticks

variable {W : Wires N C} {S : Store} (T : W.Ticks S)
variable {X Y : N}

def active : Active W.wire where
  wr f Z := W.mkMat _ (T.wr_ok f Z)
  wr_seq f g Z := W.coeff_ext fun d => (T.activeAt d).wr_seq (W.coeff f d) (W.coeff g d) Z
  wr_add f g Z := W.coeff_ext fun d => (T.activeAt d).wr_add (W.coeff f d) (W.coeff g d) Z
  wr_passive f Z := W.coeff_ext fun d => (T.activeAt d).wr_passive f Z
  wr_natural f g := W.coeff_ext fun d => (T.activeAt d).wr_natural (W.coeff f d) g
  wr_unit f := W.coeff_ext fun d => (T.activeAt d).wr_unit (W.coeff f d)
  wr_assoc f Y Z := W.coeff_ext fun d => (T.activeAt d).wr_assoc (W.coeff f d) Y Z

@[simp]
theorem coeff_wr (f : W.Mat X Y) (Z) (d) :
    W.coeff (T.active.wr f Z) d = (T.activeAt d).wr (W.coeff f d) Z := rfl

@[simp]
theorem coeff_wl (Z) (f : W.Mat X Y) (d) :
    W.coeff (T.active.wl Z f) d = (T.activeAt d).wl Z (W.coeff f d) := rfl

def move (m : S.Move) (f : W.Mat X Y) : W.Mat X Y := W.mkMat _ (T.move_ok m f)

@[simp]
theorem coeff_move (m) (f : W.Mat X Y) (d) :
    W.coeff (T.move m f) d = (T.storedAt d).move m (W.coeff f d) := rfl

/-- Inner property on through matrices, to complete the storage structure. -/
def Inner : Prop :=
  ∀ ⦃r : S.Region⦄, S.Tiny r → ∀ ⦃m : S.Move⦄, S.Agree rᶜ m 1 →
    ∃ u : IsoA (W.wire (tUnit N)) (W.wire (tUnit N)),
      (∀ ⦃j k⦄, S.Agree r j k → T.move j u.hom = T.move k u.hom) ∧
      ∀ {X Y : N} (f : W.Mat X Y), T.active.wr f (tUnit N) ≫ₐ T.active.wl Y u.hom =
        T.active.wl X u.hom ≫ₐ T.active.wr (T.move m f) (tUnit N)

variable [DirectedStore S]

def stored (inner : T.Inner) : Stored S T.active where
  move m := T.move m
  move_one f := W.coeff_ext fun d => (T.storedAt d).move_one (W.coeff f d)
  move_mul m n := fun f =>
    W.coeff_ext fun d => (T.storedAt d).move_mul m n (W.coeff f d)
  move_passive m := fun f =>
    W.coeff_ext fun d => (T.storedAt d).move_passive m f
  move_seq m := fun f g =>
    W.coeff_ext fun d => (T.storedAt d).move_seq m (W.coeff f d) (W.coeff g d)
  move_add m := fun f g =>
    W.coeff_ext fun d => (T.storedAt d).move_add m (W.coeff f d) (W.coeff g d)
  move_wr m := fun f Z =>
    W.coeff_ext fun d => (T.storedAt d).move_wr m (W.coeff f d) Z
  exists_tiny' f := by
    choose r hr hf using fun n : ℕ => (T.storedAt n).exists_tiny (W.coeff f n)
    obtain ⟨t, ht, le⟩ := DirectedStore.directed r hr
    exact ⟨t, ht, fun h => W.coeff_ext_nat fun n => hf n (h.mono (le n))⟩
  commute_move hd := fun f g =>
    W.coeff_ext fun d => (T.storedAt d).commute_move hd (W.coeff f d) (W.coeff g d)
  inner' ht := fun hm => inner ht hm

def mkRunning (inner : T.Inner) : W.Running S where
  active := T.active
  stored := T.stored inner
  activeAt := T.activeAt
  storedAt := T.storedAt
  coeff_wr := T.coeff_wr
  coeff_move m := T.coeff_move m
  rank_unit := T.rank_unit
  rank_tensor := T.rank_tensor
  rk_wr := T.rk_wr

end Ticks
end OAI.NumberTheory.Langlands.Wires

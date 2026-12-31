module

public import OAI.NumberTheory.Langlands.Win.Copy.RawCopy

/-!
# Reading a BT isomorphism on windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win.Room

variable {C : Ac.{0}} [Abel C] [Measured C] {X : Win C} {c : Clock X} {r : ℝ}
    (Q : Room c r) {Y : Type} [Lattice Y] [Ranked Y] [BT Y] {o : Y}
    (j : Y ≃o Q)
    (hm : BT.mass Y = 1) (hr : r = 1) (ho : j o = 0)
    (hs : ∀ y t, j (BT.shift y t) = BT.shift (j y) t)
    (hk : ∀ y, rk (j y) = rk y)

def isoCut (w) (u : BTWin o w) : Raw X w := Q.cut 0 w (j u.val.val)

include ho hs

theorem lift_isoCut (w) (u : BTWin o w) :
    Q.lift (Q.isoCut j w u) = j u.val.val :=
  Q.lift_cut_of_mem (by rw [shift_zero, ← ho]; exact j.monotone u.val.lower)
    (by rw [← ho, ← hs]; exact j.monotone u.val.upper)

variable [RankCC Y]

/-- Copy by an isomorphism of the BT spaces. -/
def isoCopy : Copy (BTWin.system o) c where
  map := Q.isoCut j
  mass := hm
  length w u := by
    have e (x : Raw X w) : rk x = rk (Q.lift x) := by rw [Q.rk_lift, mul_zero, zero_add]
    have eo : rk o = 0 := by rw [← hk, ho, Q.rk_zero]
    change rk (Q.isoCut j w (o := o) u) = _
    rw [e, Q.lift_isoCut j ho hs, hk, Q.law.len w.property.le]
    conv_rhs => lhs; rw [hr, sub_zero, mul_one]
    simpa only [eo, sub_zero] using (BTWin.len_eq (show BTWin o w from u)).symm
  meet w u v := by
    apply Q.lift_inj
    rw [Q.lift_inf, Q.lift_isoCut j ho hs, Q.lift_isoCut j ho hs, Q.lift_isoCut j ho hs,
      ← OrderIso.map_inf]
    rfl
  edge ht hw := by
    apply (Q.win _).injective
    rw [Q.win_edge ht hw]
    apply BTWin.ext
    change Q.lift (Q.isoCut j _ (BTWin.pref o _ _)) = _
    rw [Q.lift_isoCut j ho hs, BTWin.val_val_pref _ ht hw, BTWin.val_val_pref _ ht hw, hs, ho]
  layer {w a v} h u := by
    apply (Q.win _).injective
    rw [Q.win_layer h]
    apply BTWin.ext
    rw [val_win, Q.lift_isoCut j ho hs]
    change _ = j (BTWin.layer _ _ u).val.val
    simp only [BTWin.layer, BTWin.val_val_clip, val_win,
      OrderIso.map_sup, OrderIso.map_inf, hs, ho]
    rw [Q.lift_isoCut j ho hs]

end OAI.NumberTheory.Langlands.Win.Room

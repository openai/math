module

public import OAI.NumberTheory.RankCircuits.Leaf.Gibbs

/-!
Tagged Gibbs matcher for Activation. Compare channel pairs in TV
uniformly over inputs, after an output relabeling. The output may
include a deterministic shared tag; relabeling of payload can
depend on tag. Good for shifts decoded from overheard bits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open Leaf

variable {P Q A B : Type}

def TVPair (K L : Channel P) (r : ℝ) : Prop :=
  ∃ e : K.Out ≃ L.Out, ∀ p, ((K.k p).map e).tv (L.k p) ≤ r

theorem TVPair.pull {K L : Channel P} {r : ℝ} (h : TVPair K L r) (f : Q → P) :
    TVPair (K.pull f) (L.pull f) r :=
  let ⟨e,he⟩ := h; ⟨e, fun p => he (f p)⟩

theorem TVPair.refl (K : Channel P) : TVPair K K 0 :=
  ⟨Equiv.refl _, fun p => le_of_eq ((K.k p).tv_self)⟩

theorem TVPair.prod {K L K' L' : Channel P} {r s : ℝ}
    (h : TVPair K L r) (h' : TVPair K' L' s) :
    TVPair (K.prod K') (L.prod L') (r+s) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨e',h'⟩ := h'
  refine ⟨e.prodCongr e', fun p => ?_⟩
  exact (Prob.tv_prod ((K.k p).map e) (L.k p) ((K'.k p).map e') (L'.k p)).trans
    (add_le_add (h p) (h' p))

variable [Finite A] [Nonempty A]

def heat (C : P → A → ℝ) : Channel P := ⟨A, fun p => gibbs (C p)⟩

theorem heat_match [Finite B]
    (C D : P → A → ℝ) (t : P → B) (move : B → Equiv.Perm A)
    {M r : ℝ}
    (rp : 0 ≤ r)
    (c : ∀ p, ∃ y, C p y ≤ 0)
    (d : ∀ p, ∃ y, D p y ≤ 0)
    (h : ∀ p y,
      let z := move (t p) y
      min (C p y) (D p z) ≤ M → |D p z - C p y| ≤ r) :
    TVPair ((heat C).prod (.delta t)) ((heat D).prod (.delta t))
      (r + Nat.card A * Real.exp (-M)) := by
  let e : Equiv.Perm (A × B) :=
    { toFun := fun y => (move y.2 y.1, y.2)
      invFun := fun y => ((move y.2).symm y.1, y.2)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  refine ⟨e, fun p => ?_⟩
  obtain ⟨_,lc⟩ := c p
  obtain ⟨_,ld⟩ := d p
  refine (Prob.tv_map ((gibbs (C p)).map (move (t p))) (gibbs (D p))
    (fun y => (y,t p))).trans ?_
  refine (tv_gibbs _ _ _ rp (fun y => M ≤ C p y) (fun y => M ≤ D p y) ?_ ?_).trans
    (add_le_add le_rfl (max_le (gibbs_tail lc M) (gibbs_tail ld M)))
  · intro y hy
    have a := h p y ((min_le_left ..).trans (le_of_not_ge hy))
    linarith [(abs_le.mp a).2]
  · intro y hy
    have a := h p ((move (t p)).symm y)
    dsimp only at a
    rw [Equiv.apply_symm_apply] at a
    have b := a ((min_le_right ..).trans (le_of_not_ge hy))
    linarith [(abs_le.mp b).1]

end OAI.NumberTheory.RankCircuits.Ramp

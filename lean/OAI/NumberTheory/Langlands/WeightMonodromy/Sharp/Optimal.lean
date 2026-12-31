module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp
public import OAI.NumberTheory.Langlands.Reconstruct
import OAI.NumberTheory.Langlands.WeightMonodromy.RebuildClosure
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.WD.TopBasic
import OAI.NumberTheory.Langlands.SameJordan

/-!
# Optimality in the reconstruction data
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

/-- Sufficiency of tests for total dimension at most `n`, restricted even to
a fixed coefficient field and algebraic number embedding. -/
def Suffices (W : Type) [Group W] [TopologicalSpace W] [WeilDegree W]
    (ι : AlgClosure ℚ →+* k) (n b : ℕ) : Prop :=
  ∀ (X Y : WD k W) (w : ℝ), X.Pure w → Y.Pure w → X.r.dim ≤ n → Y.r.dim ≤ n →
    (∀ g : W, 0 < deg g → deg g ≤ b → SameJordan ι ι (X.coinv.ρ g) (Y.coinv.ρ g)) →
    SameWD ι ι X Y

omit [IsAlgClosed k] in
lemma dim_le (X : WD k W) (m : ℕ) : (X.top m).dim ≤ X.r.dim := by
  obtain hm | hm := lt_or_ge m X.r.dim
  · refine le_trans ?_ X.dim_coinv_le
    rw [← X.sum_dim_top X.N_pow_dim]
    have h := Finset.single_le_sum (f := fun i : Fin X.r.dim => (X.top i.val).dim)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨m, hm⟩ : Fin X.r.dim))
    exact h
  · rw [X.dim_top_large hm]
    exact Nat.zero_le _

variable {ι : AlgClosure ℚ →+* k} {n b : ℕ}

theorem sufficient (h : n ≤ b) : Suffices W ι n b := by
  let := reconstruction
  intro X Y w x y dx dy t
  exact (Reconstruction.bounded x y (fun _ => (dim_le ..).trans (dx.trans h))
    (fun _ => (dim_le ..).trans (dy.trans h))).mpr t

theorem necessary (wit : Witness k W n) (s : Suffices W ι n b) : n ≤ b := by
  let := reconstruction
  obtain ⟨X, Y, x, y, dx, dy, hx, hy, -, -, t, bad⟩ := wit
  by_contra! bn
  suffices SameWD ι ι X Y by
    obtain ⟨_, mx, my⟩ := this
    exact bad (mx.symm.trans my)
  apply s X Y _ x y dx.le dy.le
  intro g hg gb
  have self : SameWD ι ι X X :=
    let ⟨_, hm⟩ := Reconstruction.algebraic x ι
    ⟨_, hm, hm⟩
  have top m := (dim_le X m).trans dx.le
  have jordan := (Reconstruction.bounded x x top top).mp self g hg (by omega)
  obtain ⟨u⟩ := X.coinv_of_N_eq_zero hx
  obtain ⟨v⟩ := (Y.coinv_of_N_eq_zero hy).symm
  obtain ⟨e, he⟩ := t g hg (by omega)
  exact ((jordan.congr_right u.toLinearEquiv (u.comm g)).congr_right e he).congr_right
    v.toLinearEquiv (v.comm g)

theorem optimal (ι : AlgClosure ℚ →+* AlgClosure ℚ_[3]) (n b : ℕ) :
    Suffices (LocalWeil ℚ_[3]) ι n b ↔ n ≤ b := by
  refine ⟨fun s => ?_, sufficient⟩
  obtain rfl | hn := n.eq_zero_or_pos
  · exact Nat.zero_le _
  exact necessary (sharpness n hn) s

end OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

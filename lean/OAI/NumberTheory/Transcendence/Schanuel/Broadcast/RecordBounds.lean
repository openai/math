module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Truncation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.TangentTails
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Record
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Displacement bounds for the record map

For bounded positive temperature band and bounded width/log k
ratio, the move to the recorded state has uniformly vanishing
tail. This uses only the ThermalSystem buffer; cap-shear trick on recorded
products. No need to assume the recorder construction preserves
any stronger tail law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Presentation

namespace Pattern

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
    (X : Type) [Alphabet X] [AddCommGroup X]

def sweep : P.block X ◇ P.block X ⇝ P.block X ◇ P.block X :=
  P.zip X X ⨟ P.embed (shear id) ⨟ invG (P.zip X X)

lemma sweep_three :
    P.sweep X ⨟ swapG ⨟ invG (P.sweep X) ⨟ invG swapG ⨟ P.sweep X =
      swapG ⨟ idG ⨷ P.embed (Equiv.neg X) := by
  door!
  rintro i ⟨x,y⟩
  apply Prod.ext
  · funext j
    change x j + (y j - x j) = y j
    abel
  · funext j
    change y j - x j - (x j + (y j - x j)) = -(x j)
    abel

lemma sweep_swap {S : ThermalReg w → Type*} [Wires S] (x y : S (P.block X)) :
    ∃ z, run (P.sweep X ⨟ swapG ⨟ invG (P.sweep X) ⨟ invG swapG ⨟ P.sweep X) (x ⊠ y) = y ⊠ z := by
  rw [sweep_three, run_seq, run_swap, run_par, run_id]
  exact ⟨_, rfl⟩

end Pattern

namespace Transmission

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w} {E : ThermalSystem w}
    {A : StateSpace} {B : Broadcast} [StateSpace.Facts] [Recenter.Laws]
    (T : Transmission E P B A)
    {X : Type} [Alphabet X] [AddCommGroup X] {u : ℝ} {x y : A X}

/-- A forward free shear on a pair is a free block shear on its recording. -/
lemma sweep_record (hx : StateSpace.Caps 0 u x) (hy : StateSpace.Caps 0 u y)
    (h : run (shear id) (x ⊠ y) = x ⊠ y) :
    run (P.sweep X) (T.record x ⊠ T.record y) = T.record x ⊠ T.record y := by
  let e : (X × X) ≃+ (X × X) := {
    toEquiv := shear id
    map_add' := by
      intros
      apply Prod.ext
      · rfl
      · exact add_sub_add_comm ..
  }
  change run e.toEquiv (x ⊠ y) = _ at h
  rw [Pattern.sweep, run_seq, run_seq, ← T.record_pack hx hy]
  change run _ (run (P.embed e.toEquiv) _) = _
  rw [← T.record_run (hx.pack hy), h, T.record_pack hx hy, run_inv]

lemma tailNorm_record [E.Buffered] (hx : StateSpace.Caps 0 u x) (s : ℝ) :
    s * tailNorm (StateLimit.cold E _) (T.record x) s ≤
      400 * u ^ 2 * (width X / Real.log P.k) := by
  have hu := hx.ordered
  rcases le_total s 0 with hs | hs
  · have := width_nonneg X
    have := P.log_pos
    exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans (by positivity)
  have lo := T.sweep_record hx (StateSpace.caps_anchor _ le_rfl hu)
    (hx.lower (fun a => Equiv.subRight a))
  have hi := T.sweep_record (StateSpace.caps_anchor _ hu le_rfl) hx (hx.upper id)
  have bound := tailNorm_nested_lower (P.sweep X)
    (T.record (A.anchor X u)) (T.record x) (T.record (A.anchor X 0))
    (P.sweep_swap X _ _) (show 0 ≤ s/2 by positivity)
  rw [lo, hi, dist_self, dist_self, mul_zero, add_zero, add_zero,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    tailNorm_comm (T.record x), T.record_anchor X hu, T.record_anchor X le_rfl,
    StateLimit.tailNorm_pure] at bound
  have cold : StateLimit.cold E (P.block X) = StateLimit.pure E (P.ghz E X 0 0) := by
    rw [Pattern.ghz, mul_zero, E.ghz_zero]
    rfl
  have decay : s/2 * tailNorm (P.ghz E X 0 u) (P.ghz E X 0 0) (s/2) ≤
      100 * dist (P.ghz E X 0 u) (P.ghz E X 0 0) ^ 2 :=
    ThermalSystem.Buffered.tailNorm_ghz (P.warm_block _) (P.kmul hu) le_rfl _
  rw [(eq_div_iff P.log_pos.ne').mpr (P.dist_ghz_sq E X hu le_rfl)] at decay
  rw [cold]
  linear_combination s * bound + 4 * decay

end Transmission
end OAI.NumberTheory.Transcendence.Schanuel

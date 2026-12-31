module

import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Coil
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SpillThrob
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Recode
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# Doubling sensitivity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

namespace Coil
variable {k n : ℕ} {u : Inlet H k} [Finite C] [Nonempty C]
  (c : Coil u C) (i : Ink T) [i.Good]
  (p : Leaf T A X) (t : A → Loop n)

private abbrev port (T : Press R) (n : ℕ) := (drumLoop T n).pad (T.leaf Bool)

private lemma low_bit (y : Loop n) :
    ∃ e, (∀ j, ((0 : BS (T.page Bool)) ⊗ₛ c.sound i n j).mv e =
        c.beat i (Loop.up y) j) ∧
      e.before X ≫ᵢ (port T n).lever p t = (port T n).lever p t ≫ᵢ e.before X := by
  refine ⟨(stampPair T n).go _ y.flip.symm, ?_,
    Dial.recode (port T n) (port T n) _ _ _ _ (fun _ _ => y.flip_shift ..)⟩
  intro j
  rw [sound, i.zero_tensor_scan (T.leaf Bool), i.mv_scan, beat, Equiv.symm_symm]
  congr 1
  funext q
  rw [← Loop.flip_bit]
  rfl

private lemma high_bit {z : Loop (n+1)} (hz : z ∉ Set.range Loop.up) :
    ∃ e, (∀ j, (c.sound i (n+1) j).mv e = c.beat i z j) ∧
      e.before X ≫ᵢ (port T n).lever p t =
        (drumLoop T (n+1)).lever p (Loop.up ∘ t) ≫ᵢ e.before X := by
  let g := Equiv.ofBijective _ (Loop.bit_bijective hz)
  refine ⟨(stampLoop T _).go _ g.symm, fun j => ?_,
    Dial.recode (drumLoop ..) (port T n) _ _ _ _ (fun _ _ => z.bit_shift ..)⟩
  rw [sound, i.mv_scan]
  rfl

lemma doubleThrob (hn : n < k)
    {sh : Shoal} {width cost : ℝ} (room : sh.Room 1 width (width/2^n) cost)
    (halo : ∀ j, Halo sh (fun z (_ : Fin 1) => u.pos j (Loop.inc hn z)) (fun z => c.beat i z j)) :
    c.throb i p n t ≤ c.throb i p (n+1) (Loop.up ∘ t) + 4*cost := by
  obtain ⟨a,h⟩ := aley u (Loop.inc hn) n (c.beat i) ((port T n).lever p t) p room halo
  obtain ⟨z,hz⟩ := Loop.outside n
  have inj : Function.Injective (Loop.up (n := n)) := Loop.inc_inj _
  have hi := h (drumLoop T (n+1)) (c.sound i _) (Loop.up ∘ t)
    (fun _ => (i.clean_scan ..).mean) (fun y => z * Loop.up y)
    ((Loop.inc_inj hn).comp (fun _ _ e => inj (mul_left_cancel e)))
    (fun y => high_bit c i p t (Loop.outside_shift hz y))
  have lo := h (port T n) (fun j => 0 ⊗ₛ c.sound i n j) t
    (fun j => by
      rw [mean_tensor,mean_zero,zero_add]
      exact (i.clean_scan ..).mean) Loop.up
    ((Loop.inc_inj hn).comp inj) (low_bit c i p t)
  unfold port at lo
  rw [u.valid.tensor _ _ free_zero,Dial.throb_pad] at lo
  unfold throb
  linarith [(abs_le.mp hi).1,(abs_le.mp lo).2]

end Coil
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

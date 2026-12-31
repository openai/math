module

public import OAI.NumberTheory.Langlands.LatticeModifications.Castel
import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Active
import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Chime

/-!
# Coupling comparison for residual struck pair

Chime times the comparisons; Active handles the singled-out band,
Quiet its complement.

For Paper 4 ct:price comparison. The theorem here is the local
phase-by-phase part only, under hypotheses as precise in CastelLaw;
see downstream for using it and fulfilling hypotheses. We work
on residual prototype scans with exact Teichmüller increments and
give separate high and low precision guarantees. The swing argument
isolates the band; there we certify a trim square (fee from residue
pivot, desired plane). Off band the comparison nests after a
high-precision replacement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open FieldSetup Coil Fr Real

private lemma lift_out {ι α : Type} (t : Triptych ι) (f : ι → α) (x : α)
    {i} (hi : i ≠ .inr true) : t.lift f x i = f (t.proj i) := by
  dsimp [Triptych.lift]; split
  · exact (hi (by rfl)).elim
  · rfl

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (q : l.Quake) {s : Bool}
    (x y : (q.tags s).Framed) (h k : MGL S.n (Adele F))
    (t : S.clock.Color) (j : (q.profile s).Panel)

local notation "P" => q.profile s

private lemma frame {b} (w : q.shape.Horizon s b) :
    (q.mount x h).frame w = x.bank ((P).seat w) := by
  erw [Scope.Plate.frame_eq_bank]; rfl

private lemma enough (s : Bool) :
    4 * (q.profile s).word.length + 2 ≤ S.extraExp := by
  let f : Fin (q.profile s).word.length → S.clock.Jump :=
    fun i => S.clock.onset (.inl ((q.arr s).legEquiv i))
  have le := Fintype.card_le_of_injective f
    (fun i j h => (q.arr s).legEquiv.injective (Sum.inl.inj (congrArg Sigma.fst h)))
  rw [Fintype.card_fin] at le
  unfold extraExp; omega

private lemma seat :
    (P).seat (q.shape.bandSplit s ((P).payor j) ((P).postIndex j) t).index =
      (P).struck j := by cases j <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem casts : q.Casts x y h k t j := by
  intro α v v' m low high c
  unfold Scope.Plate.Coupling
  intro band strike i u z hit r
  have res : (q.mount x h).z = fun _ => (pTag p).z :=
    funext fun j => congrArg Tag.z (c.residual j)
  have res' (j) : (q.tags s).z j = piUnit p :=
    congrFun res ((q.arr s).panelEquiv j)
  have good := q.shape.good_bandSplit p s _ ((P).postIndex j) c.basic
  have raw := good.hit hit
  have swing := q.shape.swing_band p s _ _ c.basic c.cover hit
  let n := if i = .inr true then S.extraExp else 0
  have nle : n ≤ S.extraExp := by unfold n; split; exact le_rfl; exact Nat.zero_le _
  rw [Scope.Plate.traj_eq_take (q.mount x h) (c.ready false) raw,
    Scope.Plate.traj_eq_take (q.mount y k) (c.ready true) raw]
  apply chime _ (strike false) (strike true) (q.mount x h) (q.mount y k)
    c.split rfl res rfl c.ref u z _ n nle
    (by simpa only [n, apply_ite (fun n : ℕ => (n : ℤ)), Nat.cast_zero] using swing)
  have hp := c.pos.le.trans c.higher
  have scale {a E : ℝ} (ha : a < r) (hE : 0 ≤ E) : E * exp (-r) ≤ E * exp (-a) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ha.le)) hE
  rcases eq_or_ne i (.inr true) with rfl|ne
  · simp only [n, ite_true, Nat.sub_self, pow_zero, frame, Triptych.proj, seat]
    have ha : S.clock.extraTime t (q.StrutPanel j) false < r := hit.1
    exact active j _ c.rank (res' _) x y (c.twin_pred.mono (scale ha hp))
      v v' α m c.prim c.ne (fun i => (c.approx i).trans
        (exp_le_exp.mpr (neg_le_neg (scale ha c.pos.le)))) c.extrudes c.diff
  · simp only [n, ite_eq_right ne, Nat.sub_zero, lift_out _ _ _ ne, frame]
    exact quiet _ _ x y _ (enough q _) res' rfl
      (mul_le_mul_of_nonneg_right c.higher (exp_pos _).le)
      (fun h f => (c.twin_start h _ f).mono
        (div_le_div_of_nonneg_right (scale raw.1 hp) (Nat.cast_nonneg _)))
      ((c.matches_desk _).mono (scale raw.1 c.pos.le))

public theorem castel : CastelLaw := fun q _ x y h k t j => casts q x y h k t j

end OAI.NumberTheory.Langlands.LatticeModifications.Keep

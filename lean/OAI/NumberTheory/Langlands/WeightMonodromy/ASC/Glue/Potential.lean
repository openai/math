module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Response
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Lace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

/-!
# The pure potential on high slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

theorem moment_high (hx : X.side = .high) : X.thick.moment = X.mass := by
  rw [Shape.mass, hx]; rfl

namespace Stage

variable (g : Stage P D)
include g

theorem moment (T : Twist b A) (z : (F.slot X).Cut A) (hx : X.side = .high) :
    (k.occ T.bundle X.thick (D.read z)).moment = X.mass * rk z := by
  rw [← Surface.len, g.slot.len_eq, hx]
  exact Side.high.mass_congr (g.occ_twist T z)

private theorem moment_eq (hx : X.side = .high) (z : (F.slot X).Cut A)
    {x} (hr : k.Read T.bundle X.thick x)
    (hz : ∀ ⦃w⦄, X.thick.mass < w → D.read z w = x w) :
    (k.occ T.bundle X.thick x).moment = X.mass * rk z := by
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  rw [← g.moment T z hx]
  exact Side.high.mass_congr (g.laws.occ_congr hr (g.read_twist T z) hw (hz hw).symm)

theorem trait_anti (A) : Antitone (b.trait (A := A)) :=
  fun x y e ↦ inf_eq_right.mp ((g.mount.sup x y).symm.trans (congrArg _ (sup_eq_right.mpr e)))

variable {z : (F.slot X).Cut A} (hx : X.side = .high)
  (h : SignalLaw P T.bundle X.thick (D.read z))
include hx h

theorem pot_zero (he : X.mass = 0) : k.potential T.bundle (D.read z) = 0 :=
  h.zero_potential (by rw [g.moment T z hx, he, zero_mul])

theorem pot_lower (q : S.Flag A) (hq : ∀ t, T.bundle.Clear (b.trait (q.ge t)))
    {a c : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) :
    (∫ t in Set.Ioc a c, X.mass * rk (z ⊓ (F.slot X).st (q.ge t)) - t * rk (q.ge t)) +
      a * (X.mass * rk z) - a ^ 2 / 2 ≤ k.potential T.bundle (D.read z) := by
  have e := h.test (fun t ↦ toDual (b.trait (q.ge t)))
    (fun _ _ ht ↦ g.trait_anti A (q.ge_antitone ht)) hq ha hc
  rw [g.moment T z hx, rank_bundle, one_mul,
    intervalIntegral.integral_of_le (ha.trans hc)] at e
  refine le_trans (le_of_eq ?_) e
  congr 2
  refine integral_congr_ae (Eventually.of_forall (fun t ↦ ?_))
  have hr : rk (α := T.bundle.Cutᵒᵈ) (toDual (b.trait (q.ge t))) = rk (q.ge t) :=
    Seat.rk_trait_dual g.mount (q.ge t)
  dsimp only
  rw [hr, g.moment_eq hx (z ⊓ _) (g.laws.read_inf (g.read_twist T z) (g.laws.draw ..))]
  intro w hw
  rw [g.deck.read_inf_apply, g.deck.read_st hw]
  rfl

omit hx h in
theorem read_extend (T : Twist b A)
    {Z : Shape K} (p : X.Mask Z) (q : Y.Mask Z)
    (ha : X.Apart Y) (he : ∀ᵐ i ∂K.κ, Z.thick i = X.thick i + Y.thick i)
    (u : (F.slot Z).Cut A) :
    k.Same T.bundle (D.read u)
      (D.read ((F.res p).cut u) ⊔ D.read ((F.res q).cut u)) := by
  let v := F.into p.starts ((F.res p).cut u)
  let w := F.into q.starts ((F.res q).cut u)
  have le : v ⊔ w ≤ u :=
    sup_le ((g.slot.into_le ..).mpr le_rfl) ((g.slot.into_le ..).mpr le_rfl)
  have e : v ⊔ w = u := by
    apply g.slot.eq_of_len le
    rw [g.slot.len_eq, g.slot.len_eq]
    apply Z.side.mass_mono
    filter_upwards [ha, he, g.slot.occ_into p.starts ((F.res p).cut u),
      g.slot.occ_into q.starts ((F.res q).cut u), g.slot.occ_crop p.starts u,
      g.slot.occ_crop q.starts u, g.slot.occ_mono (show v ≤ v ⊔ w from le_sup_left),
      g.slot.occ_mono (show w ≤ v ⊔ w from le_sup_right)] with i a e hp hq cp cq l r
    rcases a with a|a
    · exact ((hq.trans (cq (by rw [e, a, zero_add]))).symm).le.trans r
    · exact ((hp.trans (cp (by rw [e, a, add_zero]))).symm).le.trans l
  filter_upwards [eventually_gt_atTop Z.thick.mass] with d hd
  calc
    _ = D.read (v ⊔ w) d := by rw [e]
    _ = _ := by rw [g.deck.read_sup_apply, g.deck.read_into _ hd, g.deck.read_into _ hd]; rfl

omit hx in
theorem pot_step (hy : Y.side = .high) (hL : Payload K X.thick Y.thick)
    {y : (F.slot Y).Cut A} (hd : P.Drive T.bundle Y.thick (D.read y))
    {r : (F.slot Y).Flag A} (hr : Answers D T (D.read z) r) :
    k.potential T.bundle (D.read z ⊔ D.read y) - k.potential T.bundle (D.read z) ≤
      Y.mass * r.pair (.ind y) + Y.mass^2 := by
  rw [pair_ind_interval (Side.high.mass_nonneg _) (hr.range g h hL),
    ← intervalIntegral.integral_const_mul, sub_le_iff_le_add', ← add_assoc]
  refine (h.increment hL hd).trans (add_le_add (add_le_add_right (le_of_eq ?_) _) ?_)
  · apply intervalIntegral.integral_congr
    intro t _
    exact g.moment_eq hy _ (g.laws.read_inf ((h.reaction hL).read t) hd.read)
      (fun w hw ↦ (g.deck.read_inf_apply ..).trans (congrArg (· ⊓ _) (hr t hw)))
  · rw [rank_bundle, moment_high hy, one_mul]
    exact half_le_self (sq_nonneg _)

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

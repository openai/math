module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.Interval

/-! Stowing gear prices, in the plain common wire. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat
open scoped Ac
open PIT

variable {N C : Ac.{0}} [Abel C] [Tensor N] {G : Type} [AddCommGroup G] {R : Graded N G}
variable (c : Coat R) (F : AF N C) (g : G)

lemma cameo_square (s : Scalar C) :
    (c.cameo F g).Square (c.cameo F g) (s.app _) (s.app _) := by
  have eq {X Y : C} (f : Mor X Y) x : f (s.app _ x) = s.app _ (f x) :=
    by
      have t : f ≫ₐ s.app Y = s.app X ≫ₐ f := s.natural f
      rw [← Mor.seq_apply,← t,Mor.seq_apply]
  intro x y h
  apply cospan_has.mpr
  rw [eq,eq,cospan_has.mp h]

lemma cameo_clock [Measured C] (s : Scalar C) (U) :
    gap ((s.app _).push (c.cameo F g).hi) ((c.cameo F g).pull U) =
      gap (s.app _).range U := by
  rw [← Mor.push_top]
  exact (sq_gap_push (c.cameo_square F g s) ⊤ U).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

namespace Boat

variable (q : Boat) (w : Height) (X Y : q.N)

lemma ship_gap (S T : q.Bags w X) :
    Tendsto (fun i => gap (S i) (T i)) q.U.f (𝓝 (gap (q.ship w X S) (q.ship w X T))) := by
  unfold gap
  rw [← (q.ferry w).inf]
  exact ((q.ferry w).size _ _).sub ((q.ferry w).size _ _)

lemma ship_move {f g}
    (e : q.load w X Y f = g) (S T) :
    Tendsto (fun i => gap ((f i).push (S i)) (T i)) q.U.f
      (𝓝 (gap (g.push (q.ship w X S)) (q.ship w Y T))) := by
  rw [← e,← (q.ferry w).push]
  exact q.ship_gap ..

lemma wash_gap (S T) :
    gap (q.wash w X S) (q.wash w X T) ≤ gap S T :=
  (RankMono.gap_le ..).trans (by rw [q.scale,one_mul])

lemma wash_move {f g}
    (e : (q.wash w X).Follows (q.wash w Y) f g) (S T) :
    gap (g.push (q.wash w X S)) (q.wash w Y T) ≤ gap (f.push S) T :=
  (e.gap_push ..).trans (by rw [q.scale,one_mul])
end Boat

namespace Fleet

variable (q : Fleet) (w : Height) (g : Grade)

lemma payD (S T) :
    gap (q.priceD w g S) (q.priceD w g T) ≤ gap S T :=
  (q.wash_gap ..).trans (Sq.gap_pull ..).le

lemma seaD (S) :
    q.rootLoD w g ≤ q.priceD w g S ∧ q.priceD w g S ≤ q.rootHiD w g :=
  ⟨(q.wash w _).monotone ((q.cameoD w g).pull_mono bot_le),
   (q.wash w _).monotone ((q.cameoD w g).pull_mono le_top)⟩

lemma payA (S T : q.FareA w g) :
    Tendsto (fun i => gap (S i) (T i)) q.U.f
      (𝓝 (gap (q.priceA w g S) (q.priceA w g T))) :=
  (q.ship_gap ..).congr fun _ => Sq.gap_pull ..

lemma cargoD (S) :
    gap (q.priceD w g S) (q.rootLoD w g) = rk S := by
  rw [gap,inf_eq_right.mpr (q.seaD w g S).1]
  unfold rootLoD priceD markD
  erw [q.rk_wash,q.rk_wash]
  exact sub_eq_iff_eq_add.mpr ((q.cameoD w g).rk_pull S)

lemma cargoA (S : q.FareA w g) :
    Tendsto (fun i => rk (S i)) q.U.f
      (𝓝 (gap (q.priceA w g S) (q.rootLoA w g))) :=
  (q.payA ..).congr fun i => by
    rw [gap,inf_bot_eq]; exact sub_eq_self.mpr (Length.sb_bot _ _)

/-- At an actual hold, every cut on the last board between the roots
comes from a family of fees. Use before passing to years, to recover
absolute washed D fees approximately. -/
lemma salvage (sur : Function.Surjective (q.ship w (q.coeff g))) (S : Sb (q.Plain w g)) :
    ∃ T, q.priceA w g T = S ⊓ q.rootHiA w g ⊔ q.rootLoA w g := by
  obtain ⟨S,rfl⟩ := sur S
  refine ⟨fun i => (q.cameoA w g i).push (S i), ?_⟩
  unfold rootHiA rootLoA priceA markA
  erw [← (q.ferry w).inf, ← (q.ferry w).sup]
  exact congrArg _ (funext fun i => Sq.pull_push ..)

lemma clockD
    (s : Scalar (q.D.socket w).H.C) (γ : Mor (q.Plain w g) (q.Plain w g))
    (t : (q.wash w (q.coeff g)).Follows (q.wash w (q.coeff g)) (s.app _) γ) (S) :
    gap (γ.push (q.rootHiD w g)) (q.priceD w g S) ≤ gap (s.app _).range S :=
  (q.wash_move _ _ _ t _ _).trans (q.CD.cameo_clock (q.D.eye w).eval g s S).le

lemma clockA
    (s : q.I → Scalar (q.A.socket w).H.C) (γ : Mor (q.Plain w g) (q.Plain w g))
    (t : q.load w (q.coeff g) (q.coeff g) (fun i => (s i).app _) = γ)
    (S : q.FareA w g) :
    Tendsto (fun i => gap ((s i).app _).range (S i)) q.U.f
      (𝓝 (gap (γ.push (q.rootHiA w g)) (q.priceA w g S))) :=
  (q.ship_move _ _ _ t (fun i => (q.cameoA w g i).hi)
    (fun i => (q.cameoA w g i).pull (S i))).congr fun i =>
    (q.CA i).cameo_clock (q.A.eye w).eval g (s i) (S i)

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

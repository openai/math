module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Instrument
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Platen
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Spin.Printed.PrintWheel
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Recover keys
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

variable {B : Base} [B.Valid] [Coherent B.R] [NeutralTensor B.R]
  [∀ v : B.R.Place, v.canSpec.Good] {G : Type} [Finite G]

theorem beaconHits [StampAPI] {H : Axes B.R} {S : SectorRay B G} {σ : Set Nat.Primes}
    (taxes : ∀ {v : B.R.Place} {T : ℝ}, Period v T → TaxKit v T)
    (axes : ∀ a, 0 < a → (H a).Law ∧ HB.Local B (H a))
    (good : S.Good) (avoid : S.r ∉ σ)
    (ec : Echo B.R) (sep : Separation H) (be : Beacon H S σ) :
    BeaconHits H S σ := by
  obtain ⟨l, sep⟩ := sep
  refine ⟨l, ?_⟩
  intro ε ep M
  obtain ⟨p,mem,large,U,m⟩ := be (M + 3)
  obtain ⟨s,r,u,j,g⟩ := sep ε ep U
  refine ⟨p,mem, by omega, s,r,j.sensor,g.sensor,?_⟩
  intro cen
  have q : Period (B.prime p) s.T := ⟨B.weight_prime p, by
    have := r.u
    unfold Spin.T; positivity⟩
  have a : 0 < (s.A:ℝ) := by linarith [r.A]
  have y := StampAPI.printed a (axes _ a).1 (axes _ a).2 good (fun i => (cen i:ℝ))
  let := Fintype.ofFinite s.posn
  let z : Platen s H S cen := ⟨_, y.wheel, fun _ => rfl⟩
  exact z.hit ec g (m s r.toOK u) ⟨q, y.vibrant p (by rintro rfl; contradiction)
    (by omega) _, taxes q⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

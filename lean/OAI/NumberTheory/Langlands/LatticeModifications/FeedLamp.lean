module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.BenchFare

/-! # Tester lamps feed all line films -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab DG Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {b : ℕ}

namespace Test.Pencil

theorem softly [RoofLaw] [PricingAPI] [Test.RFLaw]
    {S : Test ι} (P : S.Pencil d s) (M : Metal) (r : S.Rich b) {h} :
    Light.Softly (S.venue M.price h) (P.light M) s 1 := by
  refine fun w hw => ⟨one_pos, fun m X => ?_⟩
  rw [one_smul]
  exact (Price.fare_iso _ ((P.light_h M).app X)).trans
    (P.staged.fare r ⟨M.price,m.complete⟩ hw.1 hw.2 X)

end Test.Pencil

namespace Studio.Valid

variable [CanvasLaw] [Test.RFLaw] {U : Studio ι} {L : Lab ι}
  (v : U.Valid L b) (m : Seal.Mode)
include v

theorem softly {Y : Mint U.heart} {r} (y : Y.Good r) (P : U.test.Pencil d s) :
    Light.Softly ((U.stage L).sec m) (U.lamp L m Y P) s r := by
  have p := v.passport m y
  exact mul_one r ▸
    (P.softly (h := (v.priced y).feasible) _ v.rich).comp p.safe (fun _ => rfl)
      (fun _ h => p.quotes h)

theorem feeds (P : U.test.Pencil d s) :
    ((U.stage L).sec m).Feeds ((U.stage L).gen m) s (U.film P) 1 := by
  refine ⟨one_pos, fun y => ?_⟩
  rw [one_mul]
  exact ⟨_, v.softly m y P, v.draws m y P⟩

end Studio.Valid
end OAI.NumberTheory.Langlands.LatticeModifications

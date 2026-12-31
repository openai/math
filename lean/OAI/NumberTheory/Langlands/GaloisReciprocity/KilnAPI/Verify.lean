module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Ignites.Burn
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalAPI

/-!
# Verification of the peeler construction
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections FundamentalCurve

theorem KilnAPI.verify [Arith.HaveTiltTrick] [KernelAPI] [ActiveTapeAPI]
    [PenaltyAPI] [DiagonalAPI] [DeepDiagonalAPI] [RakeAPI] :
    KilnAPI where
  kiln {B} _ _ {T} _ _ c _ A _ _ := by
    choose s hs using fun (e : ℝ) (he : 0 < e) => c.exists_ignites A he
    let P : (c.seat A).Peeler :=
      ⟨fun d e n => if h : 0 < e ∧ e ≤ d then (s e h.1 n).seam A h.2 else ⟨0, 0, ⊥⟩⟩
    have hP {d e} (he : 0 < e) (hd : e ≤ d) (n) :
        P.seam d e n = (s e he n).seam A hd :=
      dite_eq_left ⟨he,hd⟩
    refine ⟨P, ?_, ?_⟩
    · obtain ⟨r, δ, hr, hδ⟩ := T.exists_diagonal true
      intro d e he hd
      constructor <;> simp only [hP he hd]
      · exact fun n => (s e he n).valid ..
      · exact (hs e he).small
      · exact (hs e he).charge
      · exact fun hf hh hj => (hs e he).leak δ (x := false) (by decide) hd hf hh hj

    · intro d e he hd
      simp only [hP he hd]
      exact ⟨fun n => (s e he n).f, fun n => (s e he n).fired .., (hs e he).thin, (hs e he).ratio⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointLieRange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Peel
import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Daybreak
import OAI.NumberTheory.Langlands.FundamentalCurve.Blot
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Glimmers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-! # Clarity at Lie levels -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Simulation WireClass

attribute [local instance] Forecast.totalKit

public theorem lieClarity [LieRange] [Simulation.API] [Peel] : LieClarity where
  rings {B} _ _ {_} _ _ _ _ _ {m} level sep x := by
    obtain ⟨t,l,full,ph⟩ := level.exists_witness
    have h := lie_weather full ph
    let W := WireClass.all (R := B.R)
    let : LengthComplete W.N := inferInstanceAs (LengthComplete B.R.N)
    have sim : CanSimulate W.N := by
      apply Simulation.API.simulate B.exists_ec.choose_spec
      refine ⟨⟨_, fun i j ne => B.coprime_prime
        (fun e => ne ((Infinite.natEmbedding _).injective e))⟩,fun r hr => ?_⟩
      have pos := h.band.mult_pos
      have w := (div_pos hr pos).le
      exact ⟨_, h.tape.neutral w, (h.tape.rank w).trans (mul_div_cancel₀ _ pos.ne')⟩
    let S := W.deck m.D.sub
    let q := W.quill m.D.sub
    have k (z : Point S.H) : Compared (q.film z) :=
      ⟨S.film_exact z,S.film_size z⟩
    have spin := h.spin W
    have nx : ¬(x.toPoint : Point S.H).IsGeneric := x.ng
    obtain ⟨M,tor,p⟩ := Point.seesTorsion (R := S.H) nx
    exact spin.rings_of_returns x.toPoint
      (Quill.Glimmers.returns k sim (Quill.printed_over spin.valid.generates)
        (sep.ratio x) (h.glimmers _ M) p)

end OAI.NumberTheory.Langlands.FundamentalCurve

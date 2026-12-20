module
public import OAI.NumberTheory.ShaAV.Seed.SpanFinish
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Seed.SpanPlain
import OAI.NumberTheory.ShaAV.Seed.SecDim

public section

namespace SAV.Span

theorem api [NNData] [MetricKit] [OAI.NumberTheory.ShaFiniteness.Pads] [TorusKit] [NNTheory]
    [Mark.Lifting] [IndexTheory] : API := by
  have := plainAPI
  constructor
  intro X _ _ _ hg F _ hF
  obtain ⟨E,hE,growth⟩ := X.finrank_forms_bounds
  obtain ⟨C₀,h⟩ := Config.finish hF (zero_lt_one.trans_le hE) growth
  obtain ⟨n,hn⟩ := eventually_primes X.slack.cofinite
  let C := C₀ + n + 1
  have hC : 1 ≤ C := Nat.succ_pos _
  have hC₀ : C₀ ≤ C := by unfold C; omega
  have hCn : n ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro K _ u τ p m L D M T le hu alg low rat pos tor cost hp hm hL vol log hM kill hard
  let c : Config hF :=
    { K, le, T, u
      uDef := hu
      uAlg := alg
      uHeight := low
      killed := ⟨M,hM,kill⟩
      τ
      τRat := rat
      D
      Dpos := pos
      torsion := tor
      L
      Lpos := hC.trans hL
      cost, p
      good := hn p (hCn.trans hp)
      m
      mpos := hm
      coupling := vol
      log_le := log }
  have result := h c hC₀ hp hL hard
  simp only [Config.tightSpan, Config.tight_iff] at result
  exact result

end SAV.Span

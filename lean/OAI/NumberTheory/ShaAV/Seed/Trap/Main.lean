module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Tests


namespace SAV.Trap

public instance [NNData] [NNTheory] [MetricKit] [DiscKit] [SmoothKit]
    [BertiniTheory] [SeedSmall.Theory] : Theory :=
  of_prepared (prepare tests)

end SAV.Trap

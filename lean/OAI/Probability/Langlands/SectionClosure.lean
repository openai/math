module

public import OAI.Probability.Langlands.Amal.Sections
import OAI.Probability.Langlands.Amal.SplitSections

open OAI.Probability.Langlands

public instance OAI.Probability.Langlands.instSplitDescentAPI : Amal.SplitDescentAPI := by
  exact Amal.split_descent

module

public import OAI.NumberTheory.RankCircuits.XL.CommonFinal
public import OAI.NumberTheory.RankCircuits.LT.Might

public section
namespace OAI.NumberTheory.RankCircuits.LT

open scoped XL.Assembly in
theorem modularity : XL.Modularity :=
  XL.Assembly.modularity_of_might might

end OAI.NumberTheory.RankCircuits.LT

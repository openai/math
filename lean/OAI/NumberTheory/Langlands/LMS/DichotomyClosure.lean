module

public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
import OAI.NumberTheory.Langlands.LMS.DichotomyProof
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists

namespace OAI.NumberTheory.Langlands.LMS

attribute [local instance] completionTheory

public theorem dichotomyAPI : DichotomyAPI := dichotomyAPI_of_revalue

end OAI.NumberTheory.Langlands.LMS

module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.CategoryTheory.Langlands.WindowWitness
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.ReplicaDense
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-! Attainment from window replica distance witnesses. -/

public section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [LengthComplete C]
    (F : TFun N (FB C))

open WindowWitness

theorem port_attained {d} (hd : 0 < d)
    (h : ∀ X Y, 0 < rank F Y → Holds F d (len C) X Y (rank F Y)) :
    (port F hd).sys.Attained := by
  let p := port F hd
  have := p.tag_complete
  apply WireSys.Attained.of_bound 2 (by norm_num)
  intro X Y hY u
  apply subset_closure
  have hm := (p.mass_eq Y).trans (port_rank F hd Y)
  obtain ⟨x, hx⟩ := h X Y (hm ▸ hY) u
  refine ⟨x, ?_⟩
  change dist (p.tag (cyl F d Y x)) (p.tag u) * p.sys.mass Y ≤
    2 * dist (p.tag (twin F d u)) (p.tag (WindowWitness.flip F d u))
  rw [p.dist_tag, p.dist_tag, hm, div_mul_eq_mul_div, ← mul_div_assoc,
    Sb.dist_eq, Sb.dist_eq]
  exact div_le_div_of_nonneg_right hx p.pos.le

end OAI.NumberTheory.Langlands.Low

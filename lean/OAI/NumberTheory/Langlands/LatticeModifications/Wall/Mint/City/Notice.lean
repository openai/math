module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.NoticeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # EO relations vanish -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
    {T : Node.Tower R.k A} {C : City S σ T} [C.Flourishes] {i : C.Site}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Node.Dulling R.k] [C.Detects]

lemma Site.sample_fades {z : i.Q.Pixel} {X : Node R.k}
    (cal : EO.Calibrated X.gd X.cap) {j}
    {u : (i.spot z).Map X} {P} (h : Node.Sample u (i.Q.value z) j 0 P) :
    Fades i z.set P := by
  obtain ⟨x,e,m⟩ := h ⟨0, by simp⟩
  have a : EO.Calibrates (Node.Map.refl X).map Node.Map.strict_refl :=
    ⟨fun _ => cal.finiteParts _, fun _ => cal.bijective.2 _,
     fun _ g => by rw [cal.bijective.1 (g.trans (map_zero _).symm),map_zero]⟩
  have d := Node.Dulling.dull (u:=Node.Map.refl X) (v:=Node.Map.refl X) a a
    (e.trans (map_zero _))
  rw [Node.Map.kPull_refl,Node.Map.kPull_refl] at d
  exact Site.detect (d.pull u) m

lemma noticed_of [Orientation R.k] [Node.SampleAPI R.k] : i.Noticed where
  paint cal _ _ _ _ _ e u r _ meas := Site.sample_fades cal (Node.SampleAPI.paint u e r meas)
  imprint cal _ _ _ _ _ _ e u r _ meas _ f := Site.sample_fades cal (Node.SampleAPI.imprint u e r meas f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

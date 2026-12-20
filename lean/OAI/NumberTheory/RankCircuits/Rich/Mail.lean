module
public import OAI.NumberTheory.RankCircuits.Backpost.Nearest
public import OAI.NumberTheory.RankCircuits.Backpost.Postage
public import OAI.NumberTheory.RankCircuits.Rich.Meet

public section

namespace OAI.NumberTheory.RankCircuits.Backpost.Postage

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC}
  {V W : C.View g} {I : NSA.Obj.{0}} [G.Small I] (p : Postage V W I)

theorem regular : Arena.Embeds.Regular p.mail where
  legal := p.legal_mail
  rich J x hx := by
    by_cases w : C.Wealth
    · obtain ⟨_,_,_,rfl⟩ := Arena.Obj.rich_projects hx
      unfold mail
      simp only [Arena.Obj.Descends.map_project]
      apply Arena.Obj.rich_project (by rich)
      apply Flag.rich_map (by rich) _ (by assumption)
      dsimp only [send]
      rich
    · have := Arena.Obj.petit_of_not hx w
      unfold mail
      rich

end OAI.NumberTheory.RankCircuits.Backpost.Postage

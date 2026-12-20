module
public import OAI.NumberTheory.RankCircuits.Rich.Flag
public import OAI.NumberTheory.RankCircuits.Flags.Round

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

variable {s : I → Grain G}

@[rich] theorem rich_steps {u : ∀ i, (s i).cell → (v i).Sub} {m : ∀ i, Nested (u i)}
    {l : ∀ i, Legal (u i)} (hv : Petit v) (hs : Petit s) (hu : Richly (fun i k => u i k)) :
    Richly (fun i => steps (s i) (u i) (m i) (l i)) := by
  change Richly u at hu
  unfold steps stepCuts; rich

@[rich] theorem rich_round {p : ∀ i, (s i).Pick}
    (hs : Petit s) (hx : Richly x) (hp : Petit p) :
    Richly (fun i => (x i).round (p i)) := by
  have := petit_ambient hx
  unfold round; rich

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

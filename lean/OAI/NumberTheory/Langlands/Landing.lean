module

public import OAI.NumberTheory.Langlands.Low.Dock.Label
public import OAI.NumberTheory.Langlands.Routes

/-!
# Landing with a prescribed battery pack

Low instance ABI. Input wires K (actor's passive model receives K);
label wires N with a pack to install. No tying the actor's entire
store to that pack: additional batteries and countable saturation are
allowed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace Store.Hom

/-- Compatibility with routes on the allocated region. -/
structure Serves {S T : Store} (ρ : S.Hom T) (r : S.Routes) (s : T.Routes) : Prop where
  region (a) : ρ.region (r.place a) = ρ.region ⊤ ⊓ s.place a
  agree (f) : T.Agree (ρ.region ⊤) (ρ.move (r.route f)) (s.route f)

end Store.Hom
namespace Low

open CategoryTheory.Langlands

variable (C : Ac.{0}) {N K : Ac.{0}} [Tensor N] [Tensor K]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [Wires.ExtensionKit.{0,0}] {S : Store.{0}} {D : ChartBook S}

/-- Low instance, with label wires mapping in through the entered wires. -/
structure Landing (M : PackOn D N) (J : TFun N K) where
  B : Cloud
  [central : B.Central]
  F : TFun B.N (FB C)
  dock : Dock B F
  enter : TFun K B.N
  label : dock.Label (J.seq enter) M

attribute [instance] Landing.central

end Low
end OAI.NumberTheory.Langlands

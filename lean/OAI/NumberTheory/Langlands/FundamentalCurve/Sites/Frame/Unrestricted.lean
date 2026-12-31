module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


namespace Frame
variable {k Z : Type} [CommRing k] [Group Z]
variable (F : Frame k Z) {c d : Context Z}

/-- Inclusion in the unrestricted site. -/
abbrev allow : DisplayMap F.site F.unrestricted.site where
  data X := ⟨X.data.val, trivial⟩
  map' f := f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

instance [F.Vertical] : IsSiteMap F.allow where
  cartesian hp hf := F.unrestricted.cartesian_of_total (F.toTotal.cartesian hf hp)

theorem agree_allow (sep) (X : F.site.Test) (s t : F.idx X ⟶ c) :
    F.unrestricted.Agree sep (F.allow.obj X) s t ↔ F.Agree sep X s t := by
  cases sep <;> rfl

/-- Inclusion on a stage. -/
abbrev allowStage (sep : Bool) (c : Context Z) :
    DisplayMap (F.stage sep c) (F.unrestricted.stage sep c) :=
  (F.unrestricted.space sep c).lift ((F.proj sep c).comp F.allow)
    (fun X => .up (F.label X)) (fun f => (F.agree_allow ..).mpr (F.agrees f))

theorem allow_proj (sep : Bool) (c : Context Z) :
    (F.allowStage sep c).comp (F.unrestricted.proj sep c) =
      (F.proj sep c).comp F.allow := rfl

theorem allow_eval (c : Context Z) :
    (F.allowStage false c).comp (F.unrestricted.eval c) = F.eval c := rfl

theorem allow_sub (sep : Bool) (s : c ⟶ d) :
    (F.allowStage sep c).comp (F.unrestricted.sub sep s) =
      (F.sub sep s).comp (F.allowStage sep d) := rfl

theorem allow_quot (c : Context Z) :
    (F.allowStage false c).comp (F.unrestricted.quot c) =
      (F.quot c).comp (F.allowStage true c) := rfl

-- verify inference
example [F.Vertical] : IsSite F.unrestricted.site := inferInstance

set_option backward.isDefEq.respectTransparency.types false in
example [F.Vertical] : IsSiteMap (F.allowStage true c) := inferInstance

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

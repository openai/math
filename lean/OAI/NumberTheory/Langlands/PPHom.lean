module

public import OAI.NumberTheory.Langlands.PPDefs

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}}

namespace RawPP

/-- Homomorphisms preserve finite lattice operations, direct image and preimage.
For homomorphisms between systems over different categories via an additive functor,
use homomorphisms into a pullback. -/
structure Hom (S T : RawPP C) where
  app : ∀ {X}, S.pred X → T.pred X
  app_top {X} : app (⊤ : S.pred X) = ⊤
  app_bot {X} : app (⊥ : S.pred X) = ⊥
  app_sup {X} (p q : S.pred X) : app (p ⊔ q) = app p ⊔ app q
  app_inf {X} (p q : S.pred X) : app (p ⊓ q) = app p ⊓ app q
  app_map {X Y} (f : Mor X Y) (p) : app (S.map f p) = T.map f (app p)
  app_pre {X Y} (f : Mor X Y) (q) : app (S.pre f q) = T.pre f (app q)

instance {S T : RawPP C} : CoeFun (S.Hom T) (fun _ => {X : C} → S.pred X → T.pred X) :=
  ⟨fun h => @h.app⟩

attribute [simp] Hom.app_top Hom.app_bot Hom.app_sup Hom.app_inf Hom.app_map Hom.app_pre

variable {D : Ac.{u}}

/-- Restrict a system along an additive functor. -/
@[instance_reducible] def pull (S : RawPP D) (F : AF C D) : RawPP C where
  pred X := S.pred (F X)
  latt := S.latt
  bound := S.bound
  map f := S.map (F.map f)
  pre f := S.pre (F.map f)

/-- Pull back a realization. -/
@[instance_reducible] def Model.pull {S : RawPP D} (M : S.Model) (F : AF C D) : (S.pull F).Model where
  El X := M.El (F X)
  group X := M.group (F X)
  act f := M.act (F.map f)
  act_aid := by simp
  act_seq := by simp
  act_add := by simp
  mem := M.mem
  le_iff := M.le_iff
  mem_top := M.mem_top
  mem_bot := M.mem_bot
  mem_sup := M.mem_sup
  mem_inf := M.mem_inf
  mem_map f := M.mem_map _
  mem_pre f := M.mem_pre _
  mem_neg := M.mem_neg

end RawPP

/-- Restrict along an additive functor. -/
@[instance_reducible] def PP.pull {D : Ac.{u}} (S : PP D) (F : AF C D) : PP C where
  toRawPP := S.toRawPP.pull F
  sound := S.sound.elim fun M => ⟨M.pull F⟩

end OAI.NumberTheory.Langlands

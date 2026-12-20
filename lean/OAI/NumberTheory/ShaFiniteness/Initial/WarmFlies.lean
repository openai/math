module
public import OAI.NumberTheory.ShaFiniteness.Initial.Warm
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Hot
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint

/-!
# Heat transfer at all widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Tile
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play
variable {u : Port} {s : Stamp} (t : Tile u s) (v : FinPlace u.d.K)

theorem hot_base : (t.hot v).base = t.base v := (t.link 0).base v

theorem deep_base : (t.deep v).base = t.enf v := (t.sepLink 0).base v

def Agrees (T : u.d.Bop) (g : (t.loc v).Hom (t.loc v)) : Prop :=
  ∀ w w', (t.can w).Sync (t.can w') (t.act T) v g

variable {T : u.d.Bop}

theorem agrees_sep (h : T.Rat) (k : u.Flies (lip s) v.1 .sep .sep T) :
    t.Agrees v T ((t.deep v).map (t.deep v) (u.playY _ _ _ _ T)) :=
  fun w w' => without_expected_type (t.sepLink w).sync (t.sepLink w') v
    (u.z.slot_spec_br (u.lip_live _) (u.has _) _ _ u.z.valid_sep u.z.valid_sep (u.sendB_cheap h) k)

theorem agrees_can (h : T.Rat) (k : u.Flies (lip s) v.1 .canon .canon T) :
    t.Agrees v T ((t.hot v).map (t.hot v) (u.playY _ _ _ _ T)) :=
  fun w w' => without_expected_type (t.link w).sync (t.link w') v
    (u.z.slot_spec_br (u.lip_live _) (u.has _) _ _ u.z.valid_canon u.z.valid_canon (u.sendB_cheap h) k)

theorem agrees_cross (h : T.Rat) (k : u.Flies (lip s) v.1 .canon .sep T) :
    t.Agrees v T ((t.hot v).map (t.deep v) (u.playY _ _ _ _ T)) :=
  fun w w' => without_expected_type (t.link w).sync (t.sepLink w') v
    (u.z.slot_spec_br (u.lip_live _) (u.has _) _ _ u.z.valid_canon u.z.valid_sep (u.sendB_cheap h) k)

variable {t v} {g : (t.loc v).Hom (t.loc v)}

theorem Agrees.eq (h : t.Agrees v T g) : t.warm v T = g :=
  (h 0 0).hot

theorem Agrees.warm (h : t.Agrees v T g) : t.Agrees v T (t.warm v T) :=
  h.eq.symm ▸ h

theorem Agrees.mul {U : u.d.Bop} {g' : (t.loc v).Hom (t.loc v)}
    (h : t.Agrees v T g) (k : t.Agrees v U g') (ht : T.Rat) (hu : U.Rat) :
    t.Agrees v (T*U) (g*g') := by
  intro w w'
  rw [act,t.action.act_mul ht hu]
  exact (h 0 w').comp (k w 0)

theorem Agrees.div {U : u.d.Bop} (e : Tower.Iso (t.loc v) (t.loc v))
    (h : t.Agrees v T e.hom) (k : t.Agrees v (T*U) g) (ht : T.Rat) (hu : U.Rat) :
    t.Agrees v U (e.inv.comp g) := by
  intro w w'
  refine (h w' 0).of_comp_injective e.bijective.1 ?_
  rw [show (t.act T).comp (t.act U) = t.act (T*U) from (t.action.act_mul ht hu).symm,
      show e.hom.comp (e.inv.comp g) = g by ext; simp]
  exact k w 0

end OAI.NumberTheory.ShaFiniteness.Init.Tile

module

public import OAI.NumberTheory.Langlands.StoragePack
public import Mathlib.Algebra.Group.Prod

/-!
# Two stores in tandem
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
variable {S T : Store}

namespace Store

theorem td_disjoint {v w : S.Region × T.Region} :
    Disjoint v w ↔ Disjoint v.1 w.1 ∧ Disjoint v.2 w.2 := by
  simp [disjoint_iff, Prod.ext_iff]

/-- Two stores, each run independently. -/
abbrev tandem (S T : Store) : Store where
  Region := S.Region × T.Region
  Move := S.Move × T.Move
  act m r := (S.act m.1 r.1, T.act m.2 r.2)
  act_bot _ := Prod.ext (S.act_bot _) (T.act_bot _)
  act_inf _ _ _ := Prod.ext (S.act_inf ..) (T.act_inf ..)
  act_sup _ _ _ := Prod.ext (S.act_sup ..) (T.act_sup ..)
  act_injective _ _ _ h := Prod.ext (S.act_injective _ (Prod.mk.inj h).1)
    (T.act_injective _ (Prod.mk.inj h).2)
  one_act _ := Prod.ext (S.one_act _) (T.one_act _)
  mul_act _ _ _ := Prod.ext (S.mul_act ..) (T.mul_act ..)
  move_ext h :=
    Prod.ext (S.move_ext (funext fun x => (Prod.mk.inj (congrFun h (x,⊥))).1))
      (T.move_ext (funext fun y => (Prod.mk.inj (congrFun h (⊥,y))).2))
  Tiny r := S.Tiny r.1 ∧ T.Tiny r.2
  tiny_bot := ⟨S.tiny_bot, T.tiny_bot⟩
  tiny_mono e h := ⟨h.1.mono e.1, h.2.mono e.2⟩
  tiny_sup h k := ⟨h.1.sup k.1, h.2.sup k.2⟩
  tiny_act _ _ h := ⟨h.1.act _, h.2.act _⟩
  split := by
    obtain ⟨m,n,h⟩ := S.split
    obtain ⟨p,q,k⟩ := T.split
    exact ⟨(m,p), (n,q), td_disjoint.mpr ⟨h,k⟩⟩
  fresh m _ h := by
    obtain ⟨x,hx⟩ := S.fresh m.1 h.1
    obtain ⟨y,hy⟩ := T.fresh m.2 h.2
    exact ⟨(x,y),hx,hy⟩
  glue' e := by
    obtain ⟨x,hx,hx'⟩ := S.glue (td_disjoint.mp e).1
    obtain ⟨y,hy,hy'⟩ := T.glue (td_disjoint.mp e).2
    exact ⟨(x,y), fun _ h => Prod.ext (hx _ h.1) (hy _ h.2),
      fun _ h => Prod.ext (hx' _ h.1) (hy' _ h.2)⟩
  extend' m _ h := by
    obtain ⟨x,x',e,e',hx,hx'⟩ := S.extend m.1 h.1
    obtain ⟨y,y',f,f',hy,hy'⟩ := T.extend m.2 h.2
    exact ⟨(x,y), (x',y'), Prod.ext e f, Prod.ext e' f',
      fun _ h => Prod.ext (hx _ h.1) (hy _ h.2),
      fun _ h => Prod.ext (hx' _ h.1) (hy' _ h.2)⟩

variable {r s t : (S.tandem T).Region} {m n : (S.tandem T).Move}

theorem tandem_agree :
    (S.tandem T).Agree r m n ↔ S.Agree r.1 m.1 n.1 ∧ T.Agree r.2 m.2 n.2 :=
  ⟨fun h => ⟨fun x hx => (Prod.mk.inj (h (x,⊥) ⟨hx,bot_le⟩)).1,
              fun x hx => (Prod.mk.inj (h (⊥,x) ⟨bot_le,hx⟩)).2⟩,
   fun h _ e => Prod.ext (h.1 _ e.1) (h.2 _ e.2)⟩

theorem tandem_bank :
    (S.tandem T).Bank r ↔ S.Bank r.1 ∧ T.Bank r.2 := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨⟨_,h.1⟩, _,h.2⟩
  · rintro ⟨⟨m,h⟩,n,k⟩
    exact ⟨(m,n), h,k⟩

theorem tandem_split :
    (S.tandem T).Split r s t ↔ S.Split r.1 s.1 t.1 ∧ T.Split r.2 s.2 t.2 :=
  ⟨fun h =>
    ⟨⟨(td_disjoint.mp h.disjoint).1, congrArg Prod.fst h.union⟩,
     (td_disjoint.mp h.disjoint).2, congrArg Prod.snd h.union⟩,
   fun h => ⟨td_disjoint.mpr ⟨h.1.disjoint, h.2.disjoint⟩, Prod.ext h.1.union h.2.union⟩⟩

end Store


namespace ChartBook

variable (B : ChartBook S) (D : ChartBook T)

abbrev tandem : ChartBook (S.tandem T) where
  Chart := B.Chart × D.Chart
  loc i := (B.loc i.1, D.loc i.2)
  tiny _ := ⟨B.tiny _, D.tiny _⟩
  empty := (B.empty, D.empty)
  loc_empty := Prod.ext B.loc_empty D.loc_empty
  exists_loc h := by
    obtain ⟨i,hi⟩ := B.exists_loc h.1
    obtain ⟨j,hj⟩ := D.exists_loc h.2
    exact ⟨(i,j), Prod.ext hi hj⟩

variable {B D} {i j k : (B.tandem D).Chart}

theorem tandem_sends {m} :
    (B.tandem D).Sends m i j ↔ B.Sends m.1 i.1 j.1 ∧ D.Sends m.2 i.2 j.2 :=
  Prod.ext_iff

theorem tandem_split :
    (B.tandem D).Split i j k ↔ B.Split i.1 j.1 k.1 ∧ D.Split i.2 j.2 k.2 :=
  Store.tandem_split

end ChartBook
end OAI.NumberTheory.Langlands

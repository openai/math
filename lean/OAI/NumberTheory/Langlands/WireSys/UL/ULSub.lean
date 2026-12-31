module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Rank ultraproduct of subsystems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

namespace UL

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I}
variable {S : I → WireSys C} {T : WireSys C} {X : C}
variable (Q : UL U S T) (V : ∀ i, (S i).Sub)

/-- Image of a family of subsystems. -/
def sub : T.Sub where
  mem {X} x := ∃ p : ∀ i, (S i).pred X, (∀ i, (V i).mem (p i)) ∧ Q.cls p = x
  top := ⟨_, fun i => (V i).top, Q.cls_top⟩
  bot := ⟨_, fun i => (V i).bot, Q.cls_bot⟩
  sup := by
    rintro X _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨_, fun i => (V i).sup (hp i) (hq i), Q.cls_sup p q⟩
  inf := by
    rintro X _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨_, fun i => (V i).inf (hp i) (hq i), Q.cls_inf p q⟩
  map := by
    rintro X Y f _ ⟨p, hp, rfl⟩
    exact ⟨_, fun i => (V i).map f (hp i), Q.cls_map f p⟩
  pre := by
    rintro X Y f _ ⟨p, hp, rfl⟩
    exact ⟨_, fun i => (V i).pre f (hp i), Q.cls_pre f p⟩
  cyl := by
    rintro Y X _ ⟨p, hp, rfl⟩
    exact ⟨_, fun i => (V i).cyl Y (hp i), Q.cls_cyl Y p⟩

theorem mem_sub {x : T.pred X} : (Q.sub V).mem x ↔
    ∃ p, (∀ i, (V i).mem (p i)) ∧ Q.cls p = x := Iff.rfl

theorem cls_mem_sub {p : ∀ i, (S i).pred X} (h : ∀ᶠ i in U.f, (V i).mem (p i)) :
    (Q.sub V).mem (Q.cls p) := by
  classical
  refine ⟨fun i => if (V i).mem (p i) then p i else ⊥, ?_,
    Q.cls_congr (h.mono fun _ hi => ite_eq_left hi)⟩
  intro i
  dsimp only
  split
  · assumption
  · exact (V i).bot

/-- The image subsystem exhibits a rank ultraproduct. -/
def subUL : UL U (fun i => (V i).sys) (Q.sub V).sys where
  cls p := ⟨Q.cls (fun i => (p i).val), _, fun i => (p i).property, rfl⟩
  surj := by
    rintro X ⟨_, p, hp, rfl⟩
    exact ⟨fun i => ⟨p i, hp i⟩, rfl⟩
  tendsto_len p := Q.tendsto_len (fun i => (p i).val)
  cls_top := (Q.sub V).incl.injective Q.cls_top
  cls_bot := (Q.sub V).incl.injective Q.cls_bot
  cls_sup p q := (Q.sub V).incl.injective
    (Q.cls_sup (fun i => (p i).val) (fun i => (q i).val))
  cls_inf p q := (Q.sub V).incl.injective
    (Q.cls_inf (fun i => (p i).val) (fun i => (q i).val))
  cls_map f p := (Q.sub V).incl.injective (Q.cls_map f (fun i => (p i).val))
  cls_pre f p := (Q.sub V).incl.injective (Q.cls_pre f (fun i => (p i).val))
  cls_cyl Y _ p := (Q.sub V).incl.injective (Q.cls_cyl Y (fun i => (p i).val))

@[simp] theorem incl_subUL_cls (p : ∀ i, (V i).sys.pred X) :
    (Q.sub V).incl ((Q.subUL V).cls p) = Q.cls (fun i => (V i).incl (p i)) := rfl

end UL
end OAI.NumberTheory.Langlands.WireSys

module

public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.WireSys.Act

/-!
# Pulling back subsystems and actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

universe u

namespace EmbOver
variable {C D : Ac} [Tensor C] [Tensor D]
variable {S : WireSys C} {T : WireSys D} {F : TFun C D} {X : C}
variable (f : S.EmbOver F T) (V : T.Sub)

/-- Preimage of a subsystem. -/
def comap : S.Sub where
  mem p := V.mem (f p)
  top {_} := by rw [f.app_top]; exact V.top
  bot {_} := by rw [f.app_bot]; exact V.bot
  inf hp hq := by rw [f.app_inf]; exact V.inf hp hq
  sup hp hq := by rw [f.app_sup]; exact V.sup hp hq
  map k _ hp := by rw [f.app_map]; exact V.map _ hp
  pre k _ hp := by rw [f.app_pre]; exact V.pre _ hp
  cyl Y _ _ hp := by rw [app_cyl]; exact V.map _ (V.cyl _ hp)

@[simp] theorem mem_comap (p : S.pred X) : (f.comap V).mem p ↔ V.mem (f p) := Iff.rfl

/-- Lift into a subsystem. -/
def lift (hf : ∀ {X} (p : S.pred X), V.mem (f p)) : S.EmbOver F V.sys where
  app p := ⟨f p, hf p⟩
  app_top := V.incl.injective f.app_top
  app_bot := V.incl.injective f.app_bot
  app_inf p q := V.incl.injective (f.app_inf p q)
  app_sup p q := V.incl.injective (f.app_sup p q)
  app_map k p := V.incl.injective (f.app_map k p)
  app_pre k p := V.incl.injective (f.app_pre k p)
  app_cyl Y _ p := V.incl.injective (f.app_cyl Y p)
  rk_app p := f.rk_app p

@[simp] theorem incl_lift (hf : ∀ {X} (p : S.pred X), V.mem (f p)) (p : S.pred X) :
    V.incl (f.lift V hf p) = f p := rfl

end EmbOver

variable {C D : Ac.{u}} [Tensor C] [Tensor D] {T : WireSys D}
variable {X : C} (F : TFun C D)

namespace Sub

/-- Pulled-back subsystem. -/
def pull (V : T.Sub) (F : TFun C D) : (T.pull F).Sub :=
  (T.pullEmb F).comap V

variable (V : T.Sub)

theorem mem_pull (p : (T.pull F).pred X) :
    (V.pull F).mem p ↔ V.mem (T.pullEmb F p) := Iff.rfl

/-- Comparison embedding. -/
def comparePull : (V.sys.pull F).Emb (V.pull F).sys :=
  (V.pull F).lift (V.incl.pull F) (fun p => p.property)

@[simp] theorem incl_comparePull (p : (V.sys.pull F).pred X) :
    (V.pull F).incl (V.comparePull F p) = V.incl.pull F p := rfl

theorem surjective_comparePull : Function.Surjective ((V.comparePull F).app (X := X)) :=
  fun p => ⟨⟨p.val, p.property⟩, rfl⟩

end Sub

namespace RightAct
variable {G : Type*} [Monoid G]

/-- Pulled-back action. -/
def pull (a : T.RightAct G) (F : TFun C D) : (T.pull F).RightAct G where
  act g := (a.act g).pull F
  act_one := by rw [act_one, Emb.pull_id]
  act_mul g h := by rw [act_mul, Emb.pull_comp]

@[simp] theorem act_pull (a : T.RightAct G) (g : G) :
    (a.pull F).act g = (a.act g).pull F := rfl

theorem fix_pull (a : T.RightAct G) (s : Set G) :
    (a.pull F).fix s = (a.fix s).pull F :=
  Sub.ext fun _ => Iff.rfl

theorem Stable.pull {a : T.RightAct G} {V : T.Sub} (h : a.Stable V) :
    (a.pull F).Stable (V.pull F) :=
  fun g _ _ hp => h g hp

theorem IsContinuous.pull [TopologicalSpace G] {a : T.RightAct G}
    (h : a.IsContinuous) : (a.pull F).IsContinuous :=
  fun _ p => h p

end RightAct
end OAI.NumberTheory.Langlands.WireSys

module

public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.PPTerm.Term
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Forward maps of predicate systems

Like pushing predicates along a natural transformation of functors, not necessarily
invertible. Only needs to preserve joins and direct image; thus gives positive
primitive output containment.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

open scoped Ac

universe u v
variable {C : Ac.{u}}

/-- Join-preserving forward-natural map. -/
structure Forward (S T : RawPP C) where
  app : ∀ {X}, S.pred X → T.pred X
  app_bot {X} : app (⊥ : S.pred X) = ⊥
  app_sup {X} (p q : S.pred X) : app (p ⊔ q) = app p ⊔ app q
  app_map {X Y} (f : Mor X Y) (p) : app (S.map f p) = T.map f (app p)

attribute [simp] Forward.app_bot Forward.app_sup Forward.app_map

variable {X Y : C}

section
variable {S T U : RawPP C}

instance : CoeFun (Forward S T) (fun _ => {X : C} → S.pred X → T.pred X) := ⟨Forward.app⟩

def Hom.toForward (f : S.Hom T) : Forward S T :=
  ⟨@f.app, f.app_bot, f.app_sup, f.app_map⟩

namespace Forward

def comp (g : Forward T U) (f : Forward S T) : Forward S U where
  app p := g (f p)
  app_bot := by simp
  app_sup := by simp
  app_map := by simp

@[simp] theorem comp_apply (g : Forward T U) (f : Forward S T) (p : S.pred X) :
    g.comp f p = g (f p) :=
  rfl

variable (h : Forward S T)

theorem mono : Monotone (fun p : S.pred X => h p) := by
  intro p q hp
  rw [← sup_eq_right, ← h.app_sup, sup_eq_right.mpr hp]

theorem app_inf_le (p q : S.pred X) :
    h (p ⊓ q) ≤ h p ⊓ h q :=
  le_inf (h.mono inf_le_left) (h.mono inf_le_right)

def pull {D : Ac.{u}} (F : AF D C) : Forward (S.pull F) (T.pull F) :=
  ⟨fun p => h p, h.app_bot, h.app_sup, fun _ => h.app_map _⟩

end Forward
end

namespace Forward

variable {S T : PP C} (h : Forward S.toRawPP T.toRawPP)

theorem app_pre_le (f : Mor X Y) (q) :
    h (S.pre f q) ≤ T.pre f (h q) := by
  rw [← T.map_le_iff, ← h.app_map]
  exact h.mono (S.map_le_iff.mpr le_rfl)

theorem app_eval_le {V : C → Type v} (t : PPTerm V X)
    {x : ∀ {Y}, V Y → S.pred Y} {y : ∀ {Y}, V Y → T.pred Y}
    (hle : ∀ ⦃Y⦄ (i : V Y), h (x i) ≤ y i) :
    h (t.eval x) ≤ t.eval y := by
  induction t with
  | var i => exact hle i
  | bot => exact h.app_bot.le
  | top => exact le_top
  | sup _ _ a b => exact (h.app_sup ..).trans_le (sup_le_sup a b)
  | inf _ _ a b => exact (h.app_inf_le ..).trans (inf_le_inf a b)
  | map _ _ a => exact (h.app_map ..).trans_le (T.map_mono _ a)
  | pre _ _ a => exact (h.app_pre_le ..).trans (T.pre_mono _ a)

end Forward
end OAI.NumberTheory.Langlands.RawPP

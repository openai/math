module

public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosed
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
public import Mathlib.Order.CompleteLattice.Defs

/-!
# Predicate subsystems, basic operations

A closed family forms a predicate system in its own right, with inclusion homomorphism.
Realizability (Sound) is inherited. Also order and lattice structure on closed families.

Write membership as `U.mem p` (since there's a sort index, `Membership` notation
would be inappropriate).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Closed

universe u v

variable {C : Ac.{u}} {S T : RawPP C} {X : C}

@[ext] theorem ext {U V : S.Closed} (h : ∀ {X} (p : S.pred X), U.mem p ↔ V.mem p) :
    U = V := by
  have : @U.mem = @V.mem := funext fun _ => funext fun p => propext (h p)
  cases U; cases V
  cases this
  rfl

/-- Predicates of a subsystem. Like a subtype; separate structure to avoid diamonds
(e.g., in case of a canonical choice of metric on predicates). -/
structure Cut (U : S.Closed) (X : C) where
  val : S.pred X
  property : U.mem val

theorem Cut.ext {U : S.Closed} {p q : U.Cut X} (h : p.val = q.val) : p = q := by
  cases p; cases q
  cases h
  rfl

section Lattice

variable (U : S.Closed) (X : C)

instance : Max (U.Cut X) := ⟨fun p q => ⟨p.1 ⊔ q.1, U.sup p.2 q.2⟩⟩
instance : Min (U.Cut X) := ⟨fun p q => ⟨p.1 ⊓ q.1, U.inf p.2 q.2⟩⟩
instance : LE (U.Cut X) := ⟨fun p q => p.1 ≤ q.1⟩
instance : LT (U.Cut X) := ⟨fun p q => p.1 < q.1⟩

instance : Lattice (U.Cut X) :=
  Function.Injective.lattice Cut.val (fun _ _ => Cut.ext) .rfl .rfl (fun _ _ => rfl)
    (fun _ _ => rfl)

instance : BoundedOrder (U.Cut X) where
  top := ⟨⊤, U.top⟩
  bot := ⟨⊥, U.bot⟩
  le_top _ := show _ ≤ (⊤ : S.pred X) from le_top
  bot_le _ := show (⊥ : S.pred X) ≤ _ from bot_le

end Lattice

/-- A closed family as predicate system. -/
def raw (U : S.Closed) : RawPP C where
  pred := U.Cut
  latt := inferInstance
  bound := inferInstance
  map f p := ⟨_, U.map f p.property⟩
  pre f q := ⟨_, U.pre f q.property⟩

/-- Inclusion. -/
def incl (U : S.Closed) : U.raw.Hom S where
  app p := p.val
  app_top := rfl
  app_bot := rfl
  app_sup _ _ := rfl
  app_inf _ _ := rfl
  app_map _ _ := rfl
  app_pre _ _ := rfl

theorem incl_injective (U : S.Closed) :
    Function.Injective (U.incl.app (X := X)) :=
  fun _ _ h => Cut.ext h

/-- A realization restricts to closed families. -/
def model (U : S.Closed) (M : S.Model) : U.raw.Model where
  toModelA := M.toModelA
  mem p := M.mem p.val
  le_iff p q := M.le_iff p.val q.val
  mem_top := M.mem_top
  mem_bot := M.mem_bot
  mem_inf p q := M.mem_inf p.val q.val
  mem_sup p q := M.mem_sup p.val q.val
  mem_map f p := M.mem_map f p.val
  mem_pre f p := M.mem_pre f p.val
  mem_neg p := M.mem_neg p.val

theorem sound (U : S.Closed) (h : S.Sound) : U.raw.Sound :=
  h.elim fun M => ⟨U.model M⟩

/-- A subsystem as sound predicate system. -/
def pp {S : PP C} (U : S.Closed) : PP C where
  toRawPP := U.raw
  sound := U.sound S.sound

/-- Map into a subsystem from a map into the full system. -/
def lift (V : T.Closed) (f : S.Hom T) (hf : ∀ {X} (p : S.pred X), V.mem (f p)) :
    S.Hom V.raw where
  app p := ⟨_, hf p⟩
  app_top := Cut.ext f.app_top
  app_bot := Cut.ext f.app_bot
  app_sup p q := Cut.ext (f.app_sup p q)
  app_inf p q := Cut.ext (f.app_inf p q)
  app_map g p := Cut.ext (f.app_map g p)
  app_pre g q := Cut.ext (f.app_pre g q)

@[simp] theorem incl_lift (V : T.Closed) (f : S.Hom T)
    (hf : ∀ {X} (p : S.pred X), V.mem (f p)) (p : S.pred X) :
    V.incl (V.lift f hf p) = f p := rfl

section Order

instance : PartialOrder S.Closed where
  le U V := ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → V.mem p
  le_refl _ _ _ := id
  le_trans _ _ _ h g _ _ hp := g (h hp)
  le_antisymm _ _ h g := ext fun _ => ⟨fun hp => h hp, fun hp => g hp⟩

instance : Min S.Closed where
  min U V :=
    { mem := fun p => U.mem p ∧ V.mem p
      top := ⟨U.top, V.top⟩
      bot := ⟨U.bot, V.bot⟩
      inf := fun p q => ⟨U.inf p.1 q.1, V.inf p.2 q.2⟩
      sup := fun p q => ⟨U.sup p.1 q.1, V.sup p.2 q.2⟩
      map := fun f _ p => ⟨U.map f p.1, V.map f p.2⟩
      pre := fun f _ p => ⟨U.pre f p.1, V.pre f p.2⟩ }

instance : Top S.Closed where
  top :=
    { mem := fun _ => True
      top := trivial
      bot := trivial
      inf := fun _ _ => trivial
      sup := fun _ _ => trivial
      map := fun _ _ _ => trivial
      pre := fun _ _ _ => trivial }

instance : InfSet S.Closed where
  sInf s :=
    { mem := fun p => ∀ U ∈ s, U.mem p
      top := fun U _ => U.top
      bot := fun U _ => U.bot
      inf := fun p q U h => U.inf (p U h) (q U h)
      sup := fun p q U h => U.sup (p U h) (q U h)
      map := fun f _ p U h => U.map f (p U h)
      pre := fun f _ p U h => U.pre f (p U h) }

instance : CompleteLattice S.Closed where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ hp := hp.1
  inf_le_right _ _ _ _ hp := hp.2
  le_inf _ _ _ h g _ _ hp := ⟨h hp, g hp⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  __ := completeLatticeOfInf S.Closed fun _ =>
    ⟨fun _ h _ _ hp => hp _ h, fun _ h _ _ hp _ hg => h hg hp⟩

@[simp] theorem mem_top (p : S.pred X) : (⊤ : S.Closed).mem p := trivial

@[simp] theorem mem_inf {U V : S.Closed} {p : S.pred X} :
    (U ⊓ V).mem p ↔ U.mem p ∧ V.mem p := Iff.rfl

@[simp] theorem mem_sInf {s : Set S.Closed} {p : S.pred X} :
    (sInf s).mem p ↔ ∀ U ∈ s, U.mem p := Iff.rfl

@[simp] theorem mem_iInf {ι : Sort*} {F : ι → S.Closed} {p : S.pred X} :
    (⨅ i, F i).mem p ↔ ∀ i, (F i).mem p := by
  simp [iInf]

end Order

end OAI.NumberTheory.Langlands.RawPP.Closed

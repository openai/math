module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.Algebra.Group.End

/-!
# Maps on cuts and flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Pushable on flags with length cost c. -/
structure Push (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  gap_le (U V : L) : gap (f U) (f V) ≤ c * gap U V

/-- Length-scaling (preserves single score laws up to scaling). -/
structure Grade (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  top : f ⊤ = ⊤
  mono : Monotone f
  len_eq (U : L) : len (f U) = c * len U

/-- Embedding up to scaling. -/
structure Embed (c : ℝ) (f : L → M) : Prop extends Grade c f where
  inf (U V : L) : f (U ⊓ V) = f U ⊓ f V

/-- Flag push by a cut map, via assembly of target cuts. -/
def push {X Y : Type*} [Flags X] [Flags Y] (f : Obj X → Obj Y) (x : X) : Y :=
  assemble Y (fun t => f (cut x t))

universe u v

/-- Same on canonical flag types, to help elaboration. -/
abbrev pushF [FTh L] [FTh M] (f : L → M) : F L → F M := push f

/-- Length-preserving order isomorphism. -/
structure RIso (L M : Type*) [RankLat L] [RankLat M] where
  toOrderIso : L ≃o M
  len_eq : ∀ U, len (toOrderIso U) = len U

namespace RIso

instance : CoeFun (RIso L M) (fun _ => L → M) := ⟨fun e => e.toOrderIso⟩

@[ext] lemma ext {f g : RIso L M} (h : ∀ U, f U = g U) : f = g := by
  cases f
  cases g
  congr
  exact DFunLike.ext _ _ h

def refl (L : Type*) [RankLat L] : RIso L L :=
  ⟨OrderIso.refl L, fun _ => rfl⟩

def symm (e : RIso L M) : RIso M L :=
  ⟨e.toOrderIso.symm, fun V => (e.len_eq _).symm.trans
    (congrArg len (e.toOrderIso.apply_symm_apply V))⟩

def trans {N : Type*} [RankLat N] (e : RIso L M) (f : RIso M N) : RIso L N :=
  ⟨e.toOrderIso.trans f.toOrderIso, fun U => (f.len_eq _).trans (e.len_eq U)⟩

instance : Group (RIso L L) where
  one := refl L
  mul e f := f.trans e
  inv := symm
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel e := ext e.toOrderIso.symm_apply_apply

end RIso
end OAI.NumberTheory.ShaFiniteness

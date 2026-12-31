module

public import OAI.NumberTheory.Langlands.Law.Swap.Defs
public import OAI.NumberTheory.Langlands.Law.Swap.Aligned
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Passing to two copies

Record operators on a doubled target slot with a closed
multiplication table. Products of arrows in the 0-to-1 block vanish.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open Ctx copies
open scoped Ac

abbrev Glyph (ι : Type) := Option (Bool ⊕ Option ι)
abbrev slot (s : Bool) : Word :=
  (leaf (.target s)).pair (leaf (.scalar Bool))

variable {ι : Type} {A : Ac.{0}} [Tensor A] {H : Bool → A}
  (op : ∀ s, ι → Mor (H s) (H s))

abbrev double (H : Bool → A) (s) := H s ⊗ₒ Reg A Bool

namespace Glyph

open CategoryTheory.Langlands

def mu : Glyph ι → Glyph ι → Option (Glyph ι)
  | none, g => some g
  | some x, none => some (some x)
  | some (.inl i), some (.inl j) => if i = j then some (some (.inl i)) else none
  | some (.inl i), some (.inr k) => if i = false then some (some (.inr k)) else none
  | some (.inr k), some (.inl i) => if i = true then some (some (.inr k)) else none
  | some (.inr _), some (.inr _) => none

def unit (A : Ac.{0}) [Tensor A] (a b : Bool) : Mor (Reg A Bool) (Reg A Bool) :=
  bipro.proj _ a ≫ₐ bipro.incl (fun _ => tUnit A) b

theorem unit_seq (a b c) :
    unit A a b ≫ₐ unit A b c = unit A a c := by simp [unit]

theorem unit_zero (a d) {b c} (h : b ≠ c) :
    unit A a b ≫ₐ unit A c d = 0 := by simp [unit, bipro.incl_proj_ne_seq _ h]

theorem unit_sum :
    unit A false false + unit A true true = aid _ := by
  refine bipro.ext_out ?_
  rintro (_|_) <;>
    simp [Mor.seq_add, unit, bipro.incl_proj_ne_seq _ (show true ≠ false by decide),
      bipro.incl_proj_ne_seq _ (show false ≠ true by decide)]

def act (s : Bool) : Glyph ι → Mor (double H s) (double H s)
  | none => aid _
  | some (.inl i) => aid (H s) ⊗ₐ unit A i i
  | some (.inr k) => point op s k ⊗ₐ unit A false true

theorem table (s : Bool) (x y : Glyph ι) :
    act op s x ≫ₐ act op s y = (mu x y).elim 0 (act op s) := by
  rcases x with -|x
  · exact Mor.aid_seq _
  rcases y with -|y
  · exact Mor.seq_aid _
  have h : true ≠ false := by decide
  rcases x with (_|_)|i <;> rcases y with (_|_)|j <;>
    simp [act, mu, tMap_seq_tMap, unit_seq, unit_zero _ _ h, unit_zero _ _ h.symm]

variable [Abel A]

theorem aligned [Measured A] (h : Aligned (point op)) :
    Aligned (act op) := by
  let f : Glyph ι → Option ι
    | some (.inr i) => i
    | _ => none
  let g : Glyph ι → Mor (Reg A Bool) (Reg A Bool)
    | none => aid _
    | some (.inl i) => unit A i i
    | some (.inr _) => unit A false true
  have eq : act op = fun s x => point op s (f x) ⊗ₐ g x := by
    funext s x
    rcases x with _|(_|_)
    · simp [act, f,g,point]
    · rfl
    · rfl
  rw [eq]
  exact (h.reindex f).tensor g

theorem double_len [Measured A] [TensorMeasured A] (s : Bool) :
    len A (double H s) = len A (H s) * 2 := by
  rw [double, len_tObj]
  simp [Reg, copies, Length.apply_bipro]

variable [TensorExact A] [QLinear A] {op} {K : Kit op}

open Port

theorem writes {T : Word} {S : Syntax (K.obj T)}
    (h : K.Allows S) (s : Bool) (e : Emb (slot s) T) (x : Glyph ι) :
    S.writes ((K.seat e).insert (act op s x)) := by
  have one : S.writes (aid _) := by simpa using S.rat 1
  have u (a b) : S.writes ((K.seat e).insert (aid (H s) ⊗ₐ unit A a b)) := by
    have t := h.unit ((Emb.inr ..).trans e) a b
    unfold Kit.seat at t
    rw [Emb.port_trans, Emb.port_inr, insert_trans, insert_inr] at t
    exact t
  rcases x with _|(i|(_|j))
  · rw [act, insert_aid]; exact one
  · exact u _ _
  · exact u _ _
  · rw [act, ← wr_seq_wl, insert_seq]
    apply S.comp _ (u _ _)
    have t := h.target s ((Emb.inl ..).trans e) j
    unfold Kit.seat at t
    rw [Emb.port_trans, Emb.port_inl, insert_trans, insert_inl] at t
    exact t

end Glyph
end OAI.NumberTheory.Langlands.Law.Swap

module

public import OAI.NumberTheory.ShaFiniteness.FS.Core
public import OAI.NumberTheory.ShaFiniteness.Tape.Cuts

/-!
# Fine cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script}

variable [TapeTheory]
namespace FS
variable (S : FS D)

@[simp] theorem fine_top : S.Fine ⊤ := ⟨S.good_top,S.tape.small_top⟩
@[simp] theorem fine_bot : S.Fine ⊥ := ⟨S.good_bot,S.tape.small_bot⟩

variable {S} {X Y : S.tape.Cut} {T : D.R}

namespace Fine

theorem inf (h : S.Fine X) (k : S.Fine Y) : S.Fine (X ⊓ Y) :=
  ⟨h.good.inf k.good,h.small.inf k.small⟩

theorem sup (h : S.Fine X) (k : S.Fine Y) : S.Fine (X ⊔ Y) :=
  ⟨h.good.sup k.good,h.small.sup k.small⟩

theorem map (hx : S.Fine X) (h : T.Rat D.n) : S.Fine ((S.tape.act T).map X) := by
  refine ⟨hx.good.map h,?_⟩
  obtain ⟨a,ha,hg,hga⟩ := h
  have h : T.Rat D.n := ⟨_,ha,hg,hga⟩
  have e := hx.small.map hga
  rwa [(Op.scalar_commute a T).eq,S.tape.act_mul h hg.rat,
    Obj.Hom.mul_map,(S.tie.scalar ha hg.rat hx.good).1] at e


theorem comap (hx : S.Fine X) (h : T.Rat D.n) : S.Fine ((S.tape.act T).comap X) := by
  refine ⟨hx.good.comap h,?_⟩
  obtain ⟨a,ha,hg,hga⟩ := h
  have h : T.Rat D.n := ⟨_,ha,hg,hga⟩
  have e := hx.small.comap hga
  rwa [S.tape.act_mul hg.rat h, Obj.Hom.mul_comap,
    (S.tie.scalar ha hg.rat hx.good).2] at e

end Fine

/-! ## Histories on fine cuts -/
variable {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem Valid.good (h : S.Valid B) : B.On S.Good :=
  h.fine.imp fun _ => Fine.good

theorem Valid.small (h : S.Valid B) : B.On S.tape.Small :=
  h.fine.imp fun _ => Fine.small

theorem Valid.adm (h : S.Valid B) : B.On S.tape.Adm :=
  h.fine.imp fun _ => Fine.adm

variable (S) in
@[simp] theorem valid_nil : S.Valid [] :=
  ⟨History.at_nil _,History.on_nil _⟩

theorem Valid.cons (h : S.Valid B) (ha : Unram D.K m.v.1) (hf : S.Fine m.X) :
    S.Valid (m :: B) := ⟨h.active.cons ha,h.fine.cons hf⟩

theorem Valid.tail (h : S.Valid (m :: B)) : S.Valid B :=
  ⟨h.active.tail,h.fine.tail⟩

theorem Valid.fine_hn (h : S.Valid B) (w) : S.Fine (S.tape.hn B w) :=
  ⟨S.tie.good_hn h.active h.good w, ((S.tape.delay_good B).opt_leader w).1⟩

end FS
end OAI.NumberTheory.ShaFiniteness

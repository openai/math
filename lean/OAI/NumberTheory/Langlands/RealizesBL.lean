module

public import OAI.NumberTheory.Langlands.LocalRealization
public import OAI.NumberTheory.Langlands.LocalSample
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Realization on the bounded-lattice closure

An evaluation passage can be arranged so all positions coming from
bounded-lattice completion (even without requiring global FG passage out
of the source) are realized in the target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF.LocalExact

open Geometry.Langlands

open scoped Ac
open BF BL

universe u

variable {C D E : Ac.{u}} [Abel C] [Abel D] [Abel E] {F : AF C D} {G : AF D E}

section compose

variable [Tau C] [Tau D] [Tau E] (h : F.LocalExact) (k : G.LocalExact)
  {A B : FB C}

theorem seq_fb : (h.seq k).fb = h.fb.seq k.fb := rfl

theorem seq_bmap (f : Mor (bd C A) (bd C B)) :
    (h.seq k).bmap f = k.bmap (h.bmap f) := by
  let I := (h.seq k).bf
  let J := h.bf.seq k.bf
  have n {X Y : FB C} (g : Mor X Y) :
      I.map ((bd C).map g) ≫ₐ aid _ = aid _ ≫ₐ J.map ((bd C).map g) := by
    rw [Mor.seq_aid, Mor.aid_seq]
    change (h.seq k).bmap _ = k.bmap (h.bmap _)
    erw [bmap_bd, bmap_bd, bmap_bd]
    rfl
  have m := (BF.loc C).natural I J (fun _ => aid _) n f
  rw [Mor.seq_aid] at m
  exact m.trans (Mor.aid_seq _)

theorem seq_bl (L : BL A) :
    (h.seq k).bl L = k.bl (h.bl L) := by
  rw [bl]
  change _ = k.bl (act (h.biso L.chart) _)
  rw [k.bl_act, k.bl_base]
  exact congrArg (fun e => act e _) (IsoA.ext (h.seq_bmap k _))

end compose

variable [GenericSeed.{u}] [Tau C]
  [TauDepth D] [Measured D] [LengthComplete D]
  [TauDepth E] [Measured E] [LengthComplete E]

/-- Any position approximable from original bounded lattices is realized. -/
def RealizesBL (h : F.LocalExact) : Prop :=
  ∀ {A : FB C}, ∀ x ∈ closure (Set.range (fun L : BL A => Finish.mk (h.bl L).toForm)),
    ∃ T, Finish.mk T = x

theorem realizesBL_seq (h : F.LocalExact) (k : G.LocalExact)
    (s : G.Scales 1) (r : k.Realizes s) : (h.seq k).RealizesBL := by
  intro A x hx
  suffices ∃ y : CForm (gen D (h.fb A)), k.cform s y = x by
    obtain ⟨y,rfl⟩ := this
    exact r y
  apply closure_minimal _ ((k.cform_isometry s).isUniformInducing.isComplete_range).isClosed hx
  rintro _ ⟨L,rfl⟩
  exact ⟨Finish.mk (h.bl L).toForm, by rw [cform_mk, form_bl, ← h.seq_bl k]⟩

end OAI.NumberTheory.Langlands.AF.LocalExact

namespace OAI.NumberTheory.Langlands.Eval

open CategoryTheory.Langlands

universe u

variable [GenericSeed.{u}] [RealizationKit.{u}] [EvalSampleKit.{u}]
  {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

theorem exists_sample_realizing (e : Eval C) :
    ∃ s : e.Sample, s.good.RealizesBL := by
  let s := e.sample
  let r := RealizationKit.get s.D
  refine ⟨{
    D := r.D
    F := s.F.seq r.F
    good := s.good.seq r.h
    len_eq X := (r.k.len_eq _).trans (s.len_eq X)
  }, s.good.realizesBL_seq r.h.toLocalExact r.k r.realizes⟩

end OAI.NumberTheory.Langlands.Eval

module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Length after a right exact functor

A reading `a` on objects comes from possibly degenerate length after a right exact functor.
It determines a reading `rkArrow` of all arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Abel D] {X Y Z : C}

/-- Read rank of an arrow from its cokernel. -/
def rkArrow (a : C → ℝ) (f : Mor X Y) : ℝ :=
  a Y - a f.range.quot

/-- Function on objects comes from length after a right exact functor. -/
def IsReading (a : C → ℝ) : Prop :=
  ∃ (D : Ac.{0}) (_ : Abel D) (F : AF C D) (l : Length D ℝ),
    F.RightExact ∧ (fun X => l (F X)) = a

variable {F : AF C D}

theorem isReading (l : Length D ℝ) (hF : F.RightExact) :
    IsReading (fun X => l (F X)) := ⟨_,inferInstance,F,l,hF,rfl⟩

theorem IsReading.precomp {b : D → ℝ} (hb : IsReading b) (hF : F.RightExact) :
    IsReading (fun X => b (F X)) := by
  obtain ⟨_,_,G,l,hG,rfl⟩ := hb
  exact isReading l (hF.seq hG)

end FundamentalCurve

open scoped Ac

namespace Length

variable {C D : Ac} [Abel C] [Abel D] {X Y Z : C} {F : AF C D}

theorem rk_add_map_right (l : Length D ℝ) (hF : F.RightExact)
    {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) (hg : g.Epic) :
    l.rk (F.map f) + l (F Z) = l (F Y) := by
  obtain ⟨h',hg'⟩ := hF h hg
  rw [← l.rk_epic hg']
  exact l.rk_add h'

theorem rk_map_right (l : Length D ℝ) (hF : F.RightExact) (f : Mor X Y) :
    l.rk (F.map f) = l (F Y) - l (F f.range.quot) :=
  eq_sub_of_add_eq (l.rk_add_map_right hF f.exact_range f.range.proj_epic)

theorem faithful_map_short (l : Length D ℝ) (hl : l.Faithful) (hF : F.RightExact)
    {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) (len : l (F Y) = l (F X) + l (F Z)) :
    ShortExactA (F.map f) (F.map g) := by
  obtain ⟨h',hg'⟩ := hF h.exact h.epic
  refine ⟨hl.monic_of_rk (add_right_cancel (b := l (F Z)) ?_),h',hg'⟩
  exact (l.rk_add_map_right hF h.exact h.epic).trans len

end Length

namespace FundamentalCurve

variable {C D : Ac.{0}} [Abel C] [Abel D] {X Y Z : C} {F : AF C D}

theorem rkArrow_read (l : Length D ℝ) (hF : F.RightExact) (f : Mor X Y) :
    rkArrow (fun X => l (F X)) f = l.rk (F.map f) :=
  (l.rk_map_right hF f).symm

namespace IsReading

variable {a : C → ℝ} (ha : IsReading a)
include ha

theorem nonneg (X : C) : 0 ≤ a X := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  exact l.nonneg _

theorem iso (e : IsoA X Y) : a X = a Y := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  exact l.iso (F.iso e)

theorem isZero (h : IsZeroA X) : a X = 0 := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  exact l.isZero (F.map_isZero h)

theorem bip (X Y : C) : a (bip X Y) = a X + a Y := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  exact (l.iso (F.bipIso X Y)).trans (l.bip _ _)

theorem rk_nonneg (f : Mor X Y) : 0 ≤ rkArrow a f := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  rw [rkArrow_read l hF]; exact l.rk_nonneg _

theorem rk_le_src (f : Mor X Y) : rkArrow a f ≤ a X := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  rw [rkArrow_read l hF]; exact l.rk_le_src _

theorem rk_le_tgt (f : Mor X Y) : rkArrow a f ≤ a Y := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  rw [rkArrow_read l hF]; exact l.rk_le_tgt _

theorem rk_epic {f : Mor X Y} (hf : f.Epic) : rkArrow a f = a Y := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  rw [rkArrow_read l hF]; exact l.rk_epic (hF.map_epic hf)

theorem zero : a 0 = 0 := ha.isZero (IsZeroA.zero _)

theorem epic_le {f : Mor X Y} (hf : f.Epic) : a Y ≤ a X :=
  (ha.rk_epic hf).symm.trans_le (ha.rk_le_src f)

theorem rk_add {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) (hg : g.Epic) :
    rkArrow a f + a Z = a Y := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  rw [rkArrow_read l hF]
  exact l.rk_add_map_right hF h hg

theorem exact_le {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) (hg : g.Epic) :
    a Y ≤ a X + a Z := by
  rw [← ha.rk_add h hg]
  exact add_le_add_left (ha.rk_le_src f) _

theorem short_le {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    a Y ≤ a X + a Z :=
  ha.exact_le h.exact h.epic

theorem rk_precomp {E : Ac.{0}} [Abel E] {G : AF E C} (hG : G.RightExact)
    {U V : E} (f : Mor U V) :
    rkArrow (fun X => a (G X)) f = rkArrow a (G.map f) :=
  let h := hG f.exact_range f.range.proj_epic
  (eq_sub_of_add_eq (ha.rk_add h.1 h.2)).symm

theorem rk_epic_seq {f : Mor X Y} (hf : f.Epic) (g : Mor Y Z) :
    rkArrow a (f ≫ₐ g) = rkArrow a g := by
  obtain ⟨_,_,F,l,hF,rfl⟩ := ha
  simp [rkArrow_read l hF, l.rk_epic_seq (hF.map_epic hf)]

theorem rk_seq_le_left (f : Mor X Y) (g : Mor Y Z) :
    rkArrow a (f ≫ₐ g) ≤ rkArrow a f := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  simp only [rkArrow_read l hF, F.map_seq]
  exact l.rk_seq_le_left ..

theorem rk_seq_le_right (f : Mor X Y) (g : Mor Y Z) :
    rkArrow a (f ≫ₐ g) ≤ rkArrow a g := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := ha
  simp only [rkArrow_read l hF, F.map_seq]
  exact l.rk_seq_le_right ..

theorem rk_incl (U : Sb X) : rkArrow a U.incl = a X - a U.quot :=
  eq_sub_of_add_eq (ha.rk_add U.short.exact U.proj_epic)

theorem rk_range (f : Mor X Y) : rkArrow a f.range.incl = rkArrow a f :=
  ha.rk_incl _

end IsReading

end FundamentalCurve
end OAI.NumberTheory.Langlands

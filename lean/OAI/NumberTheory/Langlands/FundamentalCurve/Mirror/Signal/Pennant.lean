module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.LampSignal
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild

/-! Two-layer signal sequence. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


structure Pennant (X Y : C) where
  on : BiproData.On (fun _ : Bool => Y) X
  g : Grid Addr Y

namespace Pennant

variable (p : Pennant X Y)

def insert (f : Bool → Addr → K0) : Mor Y X :=
  ∑ i, p.g.mark (f i) ≫ₐ p.on.incl i

def read (g : Bool → Addr → K0) : Mor X Y :=
  ∑ i, p.on.proj i ≫ₐ p.g.mark (g i)

section
omit [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]

include p in
lemma length : len C X = 2 * len C Y := by
  rw [show len C X = _ from (len C).iso p.on.data.iso, Length.apply_bipro,Fintype.sum_bool]
  ring

omit [Abel C] [Measured C]

lemma read_in (g i) : p.on.incl i ≫ₐ p.read g = p.g.mark (g i) := by
  rw [read,Mor.seq_sum,Finset.sum_eq_single i]
  · rw [← Mor.seq_assoc,p.on.diag,Mor.aid_seq]
  · intro j _ h; rw [← Mor.seq_assoc,p.on.off (Ne.symm h),Mor.zero_seq]
  · simp

lemma dot (f g) : p.insert f ≫ₐ p.read g = p.g.mark (∑ i, f i * g i) := by
  simp only [insert,Mor.sum_seq,Mor.seq_assoc,p.read_in,Grid.mark_mark,map_sum]

lemma dual (f : Bool → Addr → K0) (h : ∀ r, ∃ i, f i r ≠ 0) :
    ∃ g, p.insert f ≫ₐ p.read g = aid _ ∧ p.insert g ≫ₐ p.read f = aid _ := by


  choose i hi using h
  let g (j : Bool) (r : Addr) := if j = i r then (f j r)⁻¹ else 0
  have he : ∑ j, f j * g j = 1 := by
    funext r
    rw [Finset.sum_apply,Finset.sum_eq_single (i r)]
    · simp [g,hi]
    · intro j _ h; simp [g,h]
    · simp
  refine ⟨g,?_,?_⟩ <;> simp_rw [p.dot]
  · rw [he,Grid.mark_apply_one]
  · simp_rw [mul_comm (g _)]
    rw [he,Grid.mark_apply_one]

end

abbrev enter := p.insert shadow
abbrev leave := p.read light

omit [UnaryLaws]

section
omit [Measured C]

omit [TorsionLaws] [Abel C] in
lemma zero : p.enter ≫ₐ p.leave = 0 := by
  rw [enter,leave,p.dot,Fintype.sum_bool]
  simp [shadow,mul_comm]

omit [Abel C] in
lemma split_leave : ∃ f, f ≫ₐ p.leave = aid _ :=
  let ⟨_,_,h⟩ := p.dual light light_fire
  ⟨_,h⟩

lemma monic : p.enter.Monic := by
  obtain ⟨g,h,-⟩ := p.dual shadow (fun r => by
    obtain ⟨_|_,h⟩ := light_fire r
    · exact ⟨true,h⟩
    · exact ⟨false,neg_ne_zero.mpr h⟩)
  rw [← enter] at h
  intro x y e
  simpa only [← Mor.seq_apply,h,Mor.aid_apply] using congrArg (p.read g).act e

lemma epic : p.leave.Epic := by
  obtain ⟨f,h⟩ := p.split_leave
  exact fun x => ⟨f x,by rw [← Mor.seq_apply,h,Mor.aid_apply]⟩

end


lemma seq : ExactA p.enter p.leave :=
  (len_faithful C).exact_of_rk_add p.zero (by
    rw [Length.rk_monic _ p.monic,Length.rk_epic _ p.epic,p.length,two_mul])

end Pennant

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

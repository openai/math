module

public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Isomorphism on quotients

Useful spelling of the correspondence between subobjects above denominators.
Right exact functors preserve this situation.
-/

public section
namespace OAI.NumberTheory.Langlands.Mor

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}
  {a : Sb X} {b : Sb Y} {c : Sb Z}

/-- The arrow gives a bijection modulo the two denominators. -/
structure QuotIso (f : Mor X Y) (a : Sb X) (b : Sb Y) : Prop where
  pull : f.pull b = a
  range : f.range ⊔ b = ⊤

namespace QuotIso

theorem push_le (h : f.QuotIso a b) : f.push a ≤ b :=
  push_le_iff.mpr h.pull.ge

theorem seq (h : f.QuotIso a b) (k : g.QuotIso b c) :
    (f ≫ₐ g).QuotIso a c where
  pull := by rw [seq_pull, k.pull, h.pull]
  range := by
    rw [range_seq]
    apply top_le_iff.mp
    rw [← k.range]
    refine sup_le ?_ le_sup_right
    rw [← g.push_top, ← h.range, push_sup]
    exact sup_le_sup_left k.push_le _

theorem proj (a : Sb X) : a.proj.QuotIso a ⊥ where
  pull := by simp
  range := by rw [sup_bot_eq, a.proj_epic.range]

theorem exactA (h : f.QuotIso a b) : ExactA a.incl (f ≫ₐ b.proj) :=
  ExactA.iff_range.mpr (by rw [Sb.range_incl, ker_seq, Sb.ker_proj, h.pull])

theorem epic (h : f.QuotIso a b) : (f ≫ₐ b.proj).Epic :=
  epic_iff_range.mpr (by simpa only [sup_bot_eq] using (h.seq (proj b)).range)

theorem map (h : f.QuotIso a b) {D : Ac} [Abel D] {F : AF C D} (hF : F.RightExact) :
    (F.map f).QuotIso (F.sub a) (F.sub b) where
  pull := by
    rw [hF.sub_eq_ker_proj b, ← ker_seq, ← AF.map_seq]
    exact (hF h.exactA h.epic).1.range.symm
  range := by rw [← hF.sub_range, ← hF.sub_sup, h.range, F.sub_top]

variable {u : Sb X} {v w : Sb Y}

theorem pull_push (h : f.QuotIso a b) (hu : a ≤ u) : f.pull (f.push u ⊔ b) = u := by
  rw [pull_sup_push, h.pull, sup_of_le_left hu]

theorem push_pull (h : f.QuotIso a b) (hv : b ≤ v) : f.push (f.pull v) ⊔ b = v := by
  rw [Mor.push_pull, inf_sup_assoc_of_le _ hv, h.range, inf_top_eq]

theorem pull_le (h : f.QuotIso a b) (hv : b ≤ v) : a ≤ f.pull v :=
  h.pull.ge.trans (f.pull_mono hv)

theorem larger (h : f.QuotIso a b) (hv : b ≤ v) (he : f.pull v = u) :
    f.QuotIso u v := ⟨he, top_le_iff.mp (h.range.ge.trans <| sup_le_sup le_rfl hv)⟩

theorem pull_le_pull_iff (h : f.QuotIso a b) (hv : b ≤ v) (hw : b ≤ w) :
    f.pull v ≤ f.pull w ↔ v ≤ w := by
  refine ⟨fun e => ?_, fun e => f.pull_mono e⟩
  rw [← h.push_pull hv, ← h.push_pull hw]
  exact sup_le_sup (f.push_mono e) le_rfl

theorem pull_inj (h : f.QuotIso a b) (hv : b ≤ v) (hw : b ≤ w) :
    f.pull v = f.pull w ↔ v = w := by
  rw [le_antisymm_iff, h.pull_le_pull_iff hv hw, h.pull_le_pull_iff hw hv, ← le_antisymm_iff]

theorem pull_eq_iff (h : f.QuotIso a b) (hu : a ≤ u) (hv : b ≤ v) :
    f.pull v = u ↔ f.push u ⊔ b = v := by
  rw [← h.pull_inj le_sup_right hv, h.pull_push hu, eq_comm]

theorem pull_sup (h : f.QuotIso a b) (hv : b ≤ v) (hw : b ≤ w) :
    f.pull (v ⊔ w) = f.pull v ⊔ f.pull w := by
  calc
    _ = f.pull (f.push (f.pull v) ⊔ b ⊔ w) := by rw [h.push_pull hv]
    _ = _ := by rw [sup_assoc, sup_of_le_right hw, pull_sup_push]

theorem of_seq (h : (f ≫ₐ g).QuotIso a c) (k : g.QuotIso b c) : f.QuotIso a b where
  pull := by rw [← k.pull, ← seq_pull, h.pull]
  range := by
    rw [← k.pull, ← pull_sup_push, ← range_seq, h.range, pull_top]

end QuotIso
end OAI.NumberTheory.Langlands.Mor

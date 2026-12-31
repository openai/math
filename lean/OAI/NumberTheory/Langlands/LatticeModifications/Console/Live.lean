module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Screen
import OAI.NumberTheory.Langlands.WeakPullback
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ActionA.CoherentOn

/-!
# Wire properties of a live display
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {B : Bench} {W : Heart} {e : B.Eye W}

theorem Live.coherent (h : Live e) (w : e.Power) : w.T.Coherent := by
  refine ActionA.coherent_of_ext_class AF.Exact (fun a => (w.scales a).exact)
    (fun _ _ => AF.Exact.seq) ?_
  intro f g hf _ α β he Y
  obtain ⟨X,p,hp⟩ := h.cover Y
  have hx : w.T.CoherentOn (e.eval X) :=
    ((ActionA.regular_coherent _).on X).map w.m.promote
  apply (hf.map_epic hp).cancel.mp
  rw [α.natural, β.natural, he _ hx]

theorem Live.cocover (h : Live e) (Y : W.C) :
    ∃ (X : B.N) (f : Mor Y (e.eval X)), f.Monic := by
  obtain ⟨X,p,hp⟩ := h.cover Y
  obtain ⟨f,hf⟩ := h.rich.rows p.ker p.ker.proj
  have m : f.Monic := Mor.monic_iff_ker.mpr
    (p.ker.proj_epic.pull_injective (by rw [← Mor.ker_seq, hf, Mor.pull_bot]))
  let i := hp.iso p.ker.proj_epic (by simp)
  exact ⟨X, _, i.hom_monic.seq m⟩

private theorem splice (h : Live e) {Y : W.C} {X : B.N} {p : Mor Y (e.eval X)}
    (hp : p.Epic) : ∃ i, i ≫ₐ p = aid _ := by
  obtain ⟨Z,q,hq⟩ := h.cover Y
  let S : Sb (e.eval Z) := ⊤
  let s := S.incl ≫ₐ q
  have hs : s.Epic := (Mor.epic_iff_range.mpr S.range_incl).seq hq
  obtain ⟨i,hi⟩ := h.rich.columns S (s ≫ₐ p)
  have ep := Mor.epic_iff_range.mpr (hi.trans (hs.seq hp).range)
  have is := ((len_faithful W.C).monic_of_rk ((len _).rk_epic ep)).isIso ep
  obtain ⟨j,_,e⟩ := is
  exact ⟨j ≫ₐ i ≫ₐ s, by rw [Mor.seq_assoc, Mor.seq_assoc, e]⟩

theorem Live.lifts (h : Live e) (X : B.N) : Lifts (e.eval X) := by
  intro _ _ p hp f
  obtain ⟨_,i,j,q,r⟩ := f.exists_weakPull p
  obtain ⟨a,ha⟩ := splice h (p := i) (Mor.epic_iff_range.mpr
    (by rw [r, hp.range, Mor.pull_top]))
  exact ⟨a ≫ₐ j, by rw [Mor.seq_assoc, ← q, ← Mor.seq_assoc, ha, Mor.aid_seq]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Console

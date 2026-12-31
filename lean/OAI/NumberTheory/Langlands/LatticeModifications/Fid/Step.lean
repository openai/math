module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich.Shape
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rich step
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac
open Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : I → Heart}

local notation "P" => Heart.plan U H


variable (h : ∀ i, Rich (H i))

include h

/-- A roof's denominator has a section on representatives (also works for
the numerator if the given arrow is epic). Compare Stock.StepSplit. -/
lemma section_raw (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (epi : ((P).map X Y f).Epic) :
    ∃ g, (P).map Y X g ≫ₐ (P).map X Y f = aid _ := by
  choose g hg using fun i => (h i).mirror (f i)
  refine ⟨g,epi.cancel.mp ?_⟩
  rw [Mor.seq_aid, ← (P).map_seq, ← (P).map_seq]
  simp only [hg]

lemma raw (X Y : (P).cat) : Function.Surjective ((P).map X Y) := by
  intro f
  obtain ⟨W,s,g,hs,e⟩ := (P).roof f
  obtain ⟨t,et⟩ := section_raw h W X s hs.epic
  exact ⟨_, ((P).map_seq X W Y t g).trans (by rw [← e, ← Mor.seq_assoc, et, Mor.aid_seq])⟩

open Topology

private lemma realize (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) {a}
    (l : Tendsto r U.f (𝓝 a)) :
    ∃ X : (P).cat, len _ X = a ∧ ∀ i, len _ (X.rep i) = r i := by
  choose x hx using fun i => (h i).attains _ (hr i)
  have lx : Tendsto (fun i => len _ (x i)) U.f (𝓝 a) := l.congr fun i => (hx i).symm
  have ok : (P).ok x := ⟨a + 1, lx.eventually (ge_mem_nhds (by simp))⟩
  exact ⟨(P).obj x ok, tendsto_nhds_unique (U.ranked_transfers _ _) lx,hx⟩

private lemma smaller {X Y : (P).cat} (e : len _ X = len _ Y)
    (le : ∀ i, len _ (X.rep i) ≤ len _ (Y.rep i)) :
    Nonempty (IsoA X Y) := by
  choose f hf using fun i => (h i).inc (le i)
  have mono : ((P).map X Y f).Monic := (P).map_monic _ _ (.of_forall hf)
  have iso : ((P).map X Y f).IsIso := (len_faithful _).isIso_iff.mpr
    (by rw [(len _).rk_monic mono,e]; exact ⟨rfl,rfl⟩)
  exact ⟨iso.iso⟩

theorem step : Rich (Heart.step U H) where
  split f epi := by
    obtain ⟨g,rfl⟩ := raw h _ _ f
    obtain ⟨_,e⟩ := section_raw h _ _ _ epi
    exact ⟨_,e⟩
  attains r hr :=
    let ⟨X,e,_⟩ := realize h _ (fun _ => hr) tendsto_const_nhds
    ⟨X,e⟩
  iso {X Y} e := by
    let X' : (P).cat := X
    let Y' : (P).cat := Y
    have l := (U.ranked_transfers _ X').min (U.ranked_transfers _ Y')
    rw [show len _ X' = len _ Y' from e,min_self] at l
    obtain ⟨Z,z,r⟩ := realize h _ (fun i =>
      le_min ((len _).nonneg _) ((len _).nonneg _)) l
    obtain ⟨b⟩ := smaller h z (fun i => (r i).trans_le (min_le_right _ _))
    obtain ⟨a⟩ := smaller h (Y := X') (z.trans e.symm)
      (fun i => (r i).trans_le (min_le_left _ _))
    exact ⟨a.symm.trans b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fid

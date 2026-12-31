module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.FilmDiary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus
import OAI.NumberTheory.Langlands.Cyc.CycloBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockAt

/-!
# Disk backgrounds when tying two axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands


open scoped Ac
open Cyc ArithmeticShtukas

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [TensorMeasured (FG C)]

open FundamentalCurve

namespace Yoke

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {i y : J} (h : Yoke i y)
variable [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]
variable {X : B.R.N}

variable [Evaluators T.K] {d : Donor T.K} {F : TFun B.R.N (FB C)}
  {s : Still T.D.sub.sys F} {f : Cantata d F} (hf : Chorus d s f)

include hf

theorem matin_tie (x : (T.prod J).pred X)
    (hx : ∀ g ∈ d.good, T.actAt y (1,g) x = x) :
    Matin (diary f) (fun j => s.genCut ((h.tie T (d.F ^ j)).sp x)) := by
  intro ε he
  obtain ⟨Q, hp, Z, r, a, b, hb, flat, fit⟩ := h.probe d.good x hx ε he
  let c : (T.atLevel d.joined).sys.pred Z :=
    ⟨b, T.atLevel_anti d.joined_good hb⟩
  refine sharp_still s (fun j => (h.tie T (d.F ^ j)).sp x)
    ε (diary f) hp r a (fun j => T.D.action.act (d.F ^ j) b)
    (fun _ => flat ..) (fun _ => fit _) _ (Song.genCut c)
    (fun j => hf.sample j c) ?_
  intro η hη
  obtain ⟨D, hp, hd⟩ := hf.jump c hb η hη
  exact ⟨D, hp, fun j u hu t ht => hd hu (good_base _ j) ht⟩

theorem matin_fold (L : T.Lock) (hL : d.good ≤ L.H) (x : (L.prod J).pred X) :
    Matin (diary f) (fun j => s.genCut (L.unarySub.incl ((h.fold L (d.F ^ j)).sp x))) := by
  simp only [incl_fold]
  exact h.matin_tie hf _ fun g hg => L.actAt_incl _ x g (hL hg)

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot

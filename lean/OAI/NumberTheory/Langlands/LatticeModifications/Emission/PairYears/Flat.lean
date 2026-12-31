module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.UFrame.Down

/-!
# Relaying the raw readers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}

lemma Regular.usable (h : P.Regular U r s) :
    ∀ᶠ i in U.f, ∃ t, (s i).Valid t :=
  let ⟨_,_,_,v⟩ := h; v.mono fun _ c => ⟨_,c⟩

lemma Regular.relayable (h : P.Regular U r s) :
    U.Relayable (fun i => (s i).incl) r :=
  let ⟨_,t,b,v⟩ := h; ⟨t,b,v.mono fun _ c => c.scales⟩

lemma Both.ok (h : P.Both U bt n F m) (x : Batch (P.yr.machine m).N) :
    (U.ranked _).ok ((P.wide.viewer m).obj x) ↔
      (U.ranked _).ok ((P.yr.viewer m).obj x) := by
  unfold Viewer.obj glow
  have e (i) : (P.wide.lamp m i).eye.scale = (P.yr.lamp m i).eye.scale :=
    (h.wide.choose_spec.lamp i).scale.trans (h.yr.choose_spec.lamp i).scale.symm
  simp only [UFrame.ranked_ok, Lamp.eval, Bench.Eye.len_eval, e]
  rfl

variable [Serre.Available.{0}]

namespace Regular

variable (h : P.Regular U r s)

abbrev incl := h.relayable.relay
lemma scales : h.incl.Scales r := h.relayable.scales

local notation "M" => P.yr.machine m

local notation "R" => (Viewer.reader (P.yr.viewer m) (D := Idle) U)
local notation "V" => (Viewer.reader (P.wide.viewer m) (D := Idle) U)

abbrev raw (x : Sheet (M).N Idle) : Mor ((V).obj x) (h.incl ((R).obj x)) :=
  h.relayable.down ((P.wide.viewer m).obj x.box) ((P.yr.viewer m).obj x.box)
    (fun i => (s i).down ((M).value x.box i))

lemma natural (c : P.Both U bt n F m) (x y : Sheet (M).N Idle) (f : MX M x.box y.box) :
    (V).map x y f ≫ₐ h.raw (m := m) y = h.raw (m := m) x ≫ₐ h.incl.map ((R).map x y f) :=
  h.relayable.down_nat' _ _ _ (c.ok x.box) _ _ _ (c.ok y.box)
    ((P.wide.viewer m).map f) ((P.yr.viewer m).map f)
    (h.usable.mono fun i hv => hv.choose_spec.natural (f.fire i ()))

lemma cuff (c : P.Both U bt n F m) (x : Sheet (M).N Idle) (p d : MX M x.box x.box)
    (a : ∀ᶠ i in U.f, (s i).Fits (p.fire i ()) (d.fire i ())) :
    Ac.CuffPair ((V).map x x p) (h.raw (m := m) x) ((V).map x x d) :=
  h.relayable.cuffDown' _ _ _ (c.ok x.box)
    ((P.wide.viewer m).map p) ((P.wide.viewer m).map d) a

end Regular

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

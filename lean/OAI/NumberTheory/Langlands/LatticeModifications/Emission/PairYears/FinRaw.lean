module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Fin
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Flat
import OAI.NumberTheory.Langlands.Ac.CuffPair.Fins

/-!
# Propagating the slit credential to the step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} [Serre.Available.{0}]
    {P : PairYears K S} {s : P.Slides} {a : Endo (P.array U).cat}
    {r : ℝ} {m : S.Records} {F : Face} {p : P.yr.Buttons} {n : ℕ → ℕ}

private lemma prop {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (Q : ULPlan U C) (b : ∀ i, Endo (C i)) (a : Endo Q.cat)
    (e : ∀ X h, a.app (Q.obj X h) = Q.map _ _ (fun i => (b i).app (X i)))
    (X) :
    a.app (Q.totalObj X) = Q.totalMap X X (fun i => (b i).app (X i)) := by
  by_cases h : Q.ok X
  · rw [ULPlan.totalMap, dite_eq_left (And.intro h h)]
    erw [← e X h]
    have k : (Q.totalIso X h).hom ≫ₐ a.app (Q.obj X h) =
        a.app (Q.totalObj X) ≫ₐ (Q.totalIso X h).hom := a.natural _
    rw [← Mor.seq_assoc, k, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  · rw [ULPlan.totalMap, dite_eq_right (fun k => h k.1), ULPlan.totalObj, dite_eq_right h]
    have hz (f : Mor (0 : Q.cat) 0) : f = 0 := by
      rw [← Mor.seq_aid f, Mor.aid_zero, Mor.seq_zero]
    exact hz _
local notation "M" => P.yr.machine m
local notation "V" => Viewer.reader (P.wide.viewer m) (D := Idle) U

lemma Fin.raw_ker (f : Fin P U s a) (h : P.Regular U r s) (c : P.Both U p n F m)
    (x : Sheet (M).N Idle) :
    ((a.app ((V).obj x)) : Mor ((V).obj x) _).ker = (h.raw (m := m) x).ker := by
  obtain ⟨b, e, hb⟩ := f
  let X := (P.wide.viewer m).obj x.box
  let Y := (P.yr.viewer m).obj x.box
  let q (i) : Mor (X i) ((s i).incl (Y i)) := (s i).down ((M).value x.box i)
  let d (i) := (b i).app (X i)
  let g i := Classical.epsilon (fun p => Ac.CuffPair p (q i) (d i))
  have hs : ∀ᶠ i in U.f, Ac.CuffPair (g i) (q i) (d i) := by
    filter_upwards [hb, h.usable] with i bi si
    apply Classical.epsilon_spec (p := fun p => Ac.CuffPair p (q i) (d i))
    obtain ⟨_, v⟩ := si
    obtain ⟨_, _, _, _, k⟩ := v.supply ((M).value x.box i) ⊤ (Store.bank_top _)
    exact ⟨_, (Ac.CuffPair.fin k (b i) (bi _))⟩
  erw [prop _ b a e X]
  exact (h.relayable.cuffDown' X Y q (c.ok _) g d hs).ker

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

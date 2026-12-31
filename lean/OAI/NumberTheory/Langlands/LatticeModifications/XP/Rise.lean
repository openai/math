module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Elevation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory DG PIT Supply Emission

variable {ι : Type} {L : Lab ι} {A B C : Scene L}

def Lift (z : Seal.Mode) (e : A.seed.Map B.seed) (r : ℝ) : Prop :=
  ∃ F, A.At z (B.sec z).P.price ((B.gen z).pre e) r F

variable {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {p : ∀ i, Lamp (x i).bench}

abbrev Torches.pull (t : Torches x p) (f : J → I) :
    Torches (x.pull f) (fun j => p (f j)) :=
  fun j => t (f j)

section
variable [Serre.Available.{0}] {U : UFrame I} {V : UFrame J}
  (F : Face) (a : ℚ) (m : T.Records)

def echoLift (t : Narrow x) (z : Seal.Mode) (f : V.Reindex U) : Prop :=
  Lift (A := t.scene U F a m)
    (B := (t.pull f).scene V F a (m.pull f)) z
    ((x.reprise f F m).seeds (head F a).eff) 1

def widenLift (t : Narrow x) (z : Seal.Mode) (u : ∀ i, (p i).Shade (x i).lamp)
    (U : UFrame I) : Prop :=
  Lift (A := t.scene U F a m)
    (B := (t.wide u).scene U F a m) z (.id _) 1
end

def copiesMap (U : UFrame I) (W : UFrame J) :
    (W.bind fun _ => U).Reindex U where
  toFun := Sigma.snd
  tendsto' := Filter.tendsto_iff_forall_eventually_mem.mpr fun _ h =>
    W.eventually_bind.mpr (.of_forall fun _ => h)

inductive Copies {U : UFrame I} : {J : Type} → {V : UFrame J} → V.Reindex U → Prop where
| mk {κ : Type} (W : UFrame κ) : Copies (copiesMap U W)

class RiseLaw : Prop where
  echo [Serre.Available.{0}] {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : Narrow x} {U : UFrame I} {V : UFrame J}
    {F a m b s} {f : V.Reindex U} : Copies f →
    t.Backed U F a m b s →
    (t.pull f).Backed V F a (m.pull f) (fun j => b (f j)) s →
    ∀ z, echoLift F a m t z f
  wide [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : Narrow x} {U : UFrame I} {p : ∀ i, Lamp (x i).bench}
    {F a m b s} {u : ∀ i, (p i).Shade (x i).lamp} :
    t.Backed U F a m b s →
    (t.wide u).Backed U F a m b s →
    (∀ᶠ i in U.f, (u i).Sound) →
    ∀ z, widenLift F a m t z u U

lemma Lift.comp {z} {e : A.seed.Map B.seed} {f : B.seed.Map C.seed} {r s}
    (h : Lift (A := A) (B := B) z e r) (g : Lift (A := B) (B := C) z f s) :
    Lift (A := A) (B := C) z (e.comp f) (r*s) := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,g⟩ := g
  refine ⟨F ≫ G,(h.post g.runs).of_iso ?_⟩
  exact Graph.Rep.isoPre g.gen.some e

lemma elevate [Serre.Available.{0}] [RiseLaw] {U : UFrame I} {V : UFrame J}
    {f : V.Reindex U} {q : ∀ j, Lamp (x (f j)).bench}
    {u : ∀ j, (q j).Shade (x (f j)).lamp}
    {t : Narrow x} {F a m b s}
    (copies : Copies f)
    (h : t.Backed U F a m b s)
    (k : (t.pull f).Backed V F a (m.pull f) (fun j => b (f j)) s)
    (l : ((t.pull f).wide u).Backed V F a (m.pull f) (fun j => b (f j)) s)
    (sound : ∀ᶠ j in V.f, (u j).Sound)
    (z : Seal.Mode) :
    Lift (A := t.scene U F a m) (B := ((t.pull f).wide u).scene V F a (m.pull f))
      z ((x.reprise f F m).seeds (head F a).eff) 1 := by
  have H := Lift.comp (RiseLaw.echo copies h k z) (RiseLaw.wide k l sound z)
  rw [mul_one] at H
  exact H

end OAI.NumberTheory.Langlands.LatticeModifications.XP

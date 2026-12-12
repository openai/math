module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Probe
public import OAI.NumberTheory.Transcendence.Geo.PD.Theta

/-!
# Integral cycle classes

For smooth X, a cycle c of codimension a supported on Z, Z of codimension
≥ a, the Betti cycle class `c.bettiClass τ Z` is the class in degree 2a
cohomology supported on Z at embedding τ. This is characterized by
testing on Zariski open patches where Z restricts to a smooth irreducible
closed subset: one should get the fundamental class times the multiplicity
of c there.

See `CycleBettiBase`, `CycleBettiKit` below for theorems to be supplied.
-/

@[expose] public section
noncomputable section

open TopologicalSpace

namespace AlgebraicGeometry.SFT.Cycles

variable {k : Type} [Field k] {X : SchFT k} {a : ℕ}

/-- Characterization by restriction. -/
def IsBettiClass (c : X.Cycles a) (τ : k →+* ℂ) (Z : Closeds X.X)
    (z : X.suppH (Sp.pt τ) ℤ Z (2*a)) : Prop :=
  ∀ t : X.CycleTest a Z,
    t.u.pullSupp le_rfl z = c.coeff t.x • t.thom.theta (Sp.pt τ) ℤ

/-- Supported Betti cycle class. The predicate used here has a unique solution
when X is smooth and Z has codimension ≥ a. If c is not supported on Z,
the definition gives the class of its part supported on Z. -/
def bettiClass (c : X.Cycles a) (τ : k →+* ℂ) (Z : Closeds X.X) :
    X.suppH (Sp.pt τ) ℤ Z (2*a) :=
  Classical.epsilon (c.IsBettiClass τ Z)

end AlgebraicGeometry.SFT.Cycles

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AlgebraicGeometry.SFT

class CycleBettiBase : Prop extends ProbeDetect where
  exists_class {k : Type} [Field k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} (c : X.Cycles a) (τ : k →+* ℂ) {Z : Closeds X.X} (hz : X.CodimGE a Z) :
      ∃ z, c.IsBettiClass τ Z z
  enlarge {k : Type} [Field k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} (c : X.Cycles a) (τ : k →+* ℂ)
      {Z W : Closeds X.X} (hw : X.CodimGE a W) (h : Z ≤ W) (hc : c.support ≤ Z) :
      enlargeSupp h (c.bettiClass τ Z) = c.bettiClass τ W
  probe_theta {k : Type} [Field k] {X : SchFT k}
      {a : ℕ} {Z : Closeds X.X} (τ : k →+* ℂ) (t : X.ProbeTest a Z)
      (h : ThomPair (probeZero (Sp k) a) (probeZero (Sp k) a).offImm a) :
      t.v.pullSupp t.vle (h.theta (Sp.pt τ) ℤ) = t.thom.theta (Sp.pt τ) ℤ

class CycleBettiKit : Prop extends CycleBettiBase where
  codim_face {k : Type} [Field k] [CharZero k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} (p : X.Family a) (n : ℕ) :
      X.CodimGE a ((X.face n).preclosed p.cycle.support)
  face {k : Type} [Field k] {X : SchFT k} [Smooth X.π]
      {a : ℕ} (p : X.Family a) (n : ℕ) (τ : k →+* ℂ) :
      (X.face n).pullSupp le_rfl (p.cycle.bettiClass τ p.cycle.support) =
        (p.eval n).bettiClass τ ((X.face n).preclosed p.cycle.support)

end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.SFT

open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ} {Z : Closeds X.X}

namespace Cycles

lemma IsBettiClass.unique [ProbeDetect] (hz : X.CodimGE a Z)
    {c : X.Cycles a} {τ : k →+* ℂ} {z z' : X.suppH (Sp.pt τ) ℤ Z (2*a)}
    (h : c.IsBettiClass τ Z z) (h' : c.IsBettiClass τ Z z') :
    z = z' :=
  ProbeDetect.ext hz (fun t => (h t.toCycleTest).trans (h' _).symm)

variable [CycleBettiBase]

lemma isBettiClass (c : X.Cycles a) (τ : k →+* ℂ) (hz : X.CodimGE a Z) :
    c.IsBettiClass τ Z (c.bettiClass τ Z) :=
  Classical.epsilon_spec (CycleBettiBase.exists_class c τ hz)

lemma isBettiClass_iff (c : X.Cycles a) (τ : k →+* ℂ) (hz : X.CodimGE a Z)
    (z : X.suppH (Sp.pt τ) ℤ Z (2*a)) :
    c.IsBettiClass τ Z z ↔ z = c.bettiClass τ Z :=
  ⟨fun h => h.unique hz (c.isBettiClass τ hz), fun e => e.symm ▸ c.isBettiClass τ hz⟩

lemma probe_bettiClass (c : X.Cycles a) (τ : k →+* ℂ) (hz : X.CodimGE a Z)
    (t : X.ProbeTest a Z)
    (h : ThomPair (probeZero (Sp k) a) (probeZero (Sp k) a).offImm a) :
    t.u.pullSupp le_rfl (c.bettiClass τ Z) =
      c.coeff t.x • t.v.pullSupp t.vle (h.theta (Sp.pt τ) ℤ) := by
  rw [CycleBettiBase.probe_theta]
  exact c.isBettiClass τ hz t.toCycleTest

lemma bettiClass_add (c d : X.Cycles a) (τ : k →+* ℂ) (hz : X.CodimGE a Z) :
    (c+d).bettiClass τ Z = c.bettiClass τ Z + d.bettiClass τ Z := by
  symm
  rw [← isBettiClass_iff _ _ hz]
  intro t
  rw [map_add, coeff_add, add_smul, c.isBettiClass τ hz t, d.isBettiClass τ hz t]

lemma bettiClass_zero (τ : k →+* ℂ) (hz : X.CodimGE a Z) :
    bettiClass (0 : X.Cycles a) τ Z = 0 := by
  symm
  rw [← isBettiClass_iff _ _ hz]
  intro t
  rw [map_zero, coeff_zero, zero_smul]

lemma bettiClass_neg (c : X.Cycles a) (τ : k →+* ℂ) (hz : X.CodimGE a Z) :
    (-c).bettiClass τ Z = -(c.bettiClass τ Z) := by
  rw [eq_neg_iff_add_eq_zero, ← bettiClass_add _ _ _ hz, neg_add_cancel, bettiClass_zero _ hz]

lemma bettiClass_sub (c d : X.Cycles a) (τ : k →+* ℂ) (hz : X.CodimGE a Z) :
    (c-d).bettiClass τ Z = c.bettiClass τ Z - d.bettiClass τ Z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, bettiClass_add _ _ _ hz, bettiClass_neg _ _ hz]

end Cycles

lemma Family.pullSupp_bettiClass [CycleBettiKit] [Smooth X.cylinder.π]
    (p : X.Family a) (n : ℕ) (τ : k →+* ℂ)
    {W : Closeds X.cylinder.X} (hw : X.cylinder.CodimGE a W) (hc : p.cycle.support ≤ W)
    (hz : X.CodimGE a Z) (h : (X.face n).preclosed W ≤ Z) :
    (X.face n).pullSupp h (p.cycle.bettiClass τ W) = (p.eval n).bettiClass τ Z := by
  have h' := ((X.face n).preclosed_mono hc).trans h
  rw [← CycleBettiBase.enlarge _ _ hw hc le_rfl,
    ← CycleBettiBase.enlarge _ _ hz h' (p.support_eval n),
    ← CycleBettiKit.face, Hom.pullSupp_enlargeSupp, Hom.enlargeSupp_pullSupp]

end AlgebraicGeometry.SFT

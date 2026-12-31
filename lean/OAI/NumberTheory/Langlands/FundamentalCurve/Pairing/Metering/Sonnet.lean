module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Invoice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reference
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Blot

/-!
# Matching the twin target to the snap difference
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open Sites Forms HeckeLFunctions Align Permission CompactlySupported
open scoped PTensor

lemma snap_spray {G : Type} [Group G] [TopologicalSpace G] (H : Harmonic G)
    {U : Set (TimeGroup G)} (h : IsOpen U) {f} (hf : f ∉ U) :
    H.pullTens (snap h hf).sub ∘L Tens.pair (0 : Fin 2) 1 = spray H 1 f := by
  ext u v
  rw [ContinuousLinearMap.comp_apply,Tens.pair_tmul,spray_tmul,H.pullTens_mul]
  have e (i : Fin 2) x : Legs.single ℝ i (x : H) = Legs.single ℂ i x := rfl
  simp only [e,H.pullLegs_single,snap_0,snap_1,Harmonic.pull_one]
  rfl

variable {k : Type} [Field k] (K : Kit k)

public lemma spray_rt {U : Set K.G.Z} (h : IsOpen U) {f} (hf : f ∉ U) (t) :
    rt K h hf t = spray K.H 0 1 t - spray K.H 1 f t := by
  rw [spray_one,← snap_spray _ h hf]
  rfl

lemma pull_diff {A N : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup N] [Module ℝ N]
    (g : A →ₗ[ℝ] A) (x : N →ₗ[ℝ] A) (m : ℝ) (p : N) (a b c : A)
    (ha : g a = b) (hp : g (x p) = c) :
    let z := a - x (m • p)
    z - g z = a - b + m • (c - x p) := by
  dsimp only
  rw [map_sub, ha, map_smul, map_smul, hp, smul_sub]
  abel

public lemma due_rp [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]
    {w : Bay K.G} {f : K.G.Z} {p : C_c(K.G.Pt, ℝ)}
    (R : Reservation w f p) (a : w.Disc) :
    rp K w.isOpen R.off p (w.ink a) = R.due a (graphMu a.cc) := by
  have h : K.G.divPull (snap w.isOpen R.off) (w.unary 0 p) =
      w.unary 1 (K.G.turn f p) := by
    rw [Bay.unary,K.G.divPull_unary,snap_0]
  have e := pull_diff (A := w.Bill) (K.G.divPull (snap w.isOpen R.off))
    (w.unary 0) (graphMu a.cc) p (w.graph a) (R.part a) (w.unary 1 (K.G.turn f p))
    (R.snapNote a) h
  exact e

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

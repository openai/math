module

public import OAI.NumberTheory.Langlands.Cyc.Chamber
public import OAI.NumberTheory.Langlands.Fr.Analytic
public import OAI.NumberTheory.Langlands.Cyc.Polynomial
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family

/-!
# Analytic families on the chamber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticShtukas

open Cyc BLine LatticeModifications FieldSetup

/-- Pulling regular entry approximations back along an arbitrary map to
classical coordinates suffices, as long as the root system pulls back to
regular Witt functions. -/
lemma LatticeModifications.FieldSetup.Scope.Family.analytic
    {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}
    {Z : Type} {r : Subring (Z → FrameC p)}
    {s : Study (K p)} {V : Set (BLine (K p))}
    {e : ℕ → Z → AinfC p} {π : K p → Z}
    (he : ∀ n, s.WRegOn V (fun z => e n (π z)))
    (hr : ∀ f ∈ r, Gauss.Regular e f)
    (hu : Scope.UniformRing r) (law : l.FamilyLaw)
    {a k} {X : Z → l.Plate a k} (h : Scope.Family r X)
    (d b j) :
    let T := fun z => (X (π z)).path d b j
    (∀ z z', (T z).Λ = (T z').Λ) ∧ Fr.Analytic s V (fun z => (T z).M) := by
  obtain ⟨lat, step, reg⟩ := law hu h d b j
  exact ⟨fun _ _ => lat _ _, step.map (fun f z => f (π z)),
    fun u _ i j => Fr.approximates_of_regular he (hr _ ((reg u).val i j)),
    fun u _ i j => Fr.approximates_of_regular he (hr _ ((reg u).inv i j)),
    fun _ _ => Fr.height_eq_of_red (fun u _ => (reg u).red _ _)⟩

namespace Cyc.Chamber

variable {p : ℕ} [Fact p.Prime] {o : K p} {target : Set (K p)} {T δ D : ℝ}
    (H : Chamber o target T δ D)

abbrev Point := {z // pt z ∈ H.openSet}

def origin : H.Point := ⟨o, H.covers H.mem⟩

lemma good {z} (hz : pt z ∈ H.openSet) : Good z := by
  obtain ⟨b, bp, hb⟩ := H.banded
  exact ((pt_mem_band bp.le).mp (hb hz)).1

open Classical in
def proj (z : K p) : H.Point :=
  if hz : pt z ∈ H.openSet then ⟨z,hz⟩ else H.origin

lemma proj_mem {z} (hz : pt z ∈ H.openSet) : H.proj z = ⟨z, hz⟩ :=
  dite_eq_left hz

lemma proj_center : H.proj o = H.origin := H.proj_mem (H.covers H.mem)

abbrev root := roots (Subtype.val : H.Point → K p)

lemma root_spec : Gauss.Root H.root := roots_spec fun z => (H.good z.2).disk

lemma root_B : Gauss.Regular H.root (fun z =>
    algebraMap _ (FrameC p) (B z.1)) := by
  obtain ⟨b, bp, hb⟩ := H.banded
  refine regular_B (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos bp) (psub p))) ?_
  intro z
  obtain ⟨g, gv⟩ := (pt_mem_band bp.le).mp (hb z.2)
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr g.2), le_div_iff₀' (psub p)]
  simpa only [v, mul_neg, neg_neg] using neg_le_neg gv.le

end Cyc.Chamber
end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.StageHan
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han.Calibrate

/-!
# Calibration by grid thinning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Role

lemma Pier.calibrator [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l)
    {b : Audio f C P v} (fc : Forecast r b) :
    Calibrator r b := by
  intro k X N stall d L good sub stable t
  obtain ⟨a, w⟩ := Tempo.obtain_tempo stall.visit.staff X.valid
  refine Han.calibrated good stable (fun g => Pi.single a g) ?_ ?_
  · intro g hg
    constructor
    · intro i
      by_cases hi : i = a <;> simp [hi, hg.le]
    · simpa only [zero_add, show X.factor 0 = 1 by simp [factor], one_mul] using
        factor_step w.mem 0 g
  · intro i z hz m mp low g h H cost pos buffer n δ hd
    have stall' : (X.loop (t i)).Stall N := ⟨fun _ => d, stall.good, stall.staff⟩
    exact stageHan pier stall' w (fc.mint stall').rich (sub hz) low mp cost pos buffer n hd

end OAI.NumberTheory.Langlands.LatticeModifications.Glass

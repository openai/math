module

public import OAI.NumberTheory.Transcendence.Geo.PD.Probe
public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim

/-! # Maps to the probe from equations -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {a : ℕ}

lemma rdim_pline (x : (pline S).X) : (pline S).π.rdim x = 1 :=
  ProjectiveLine.rdim_π x

instance smooth_probe : Smooth (probe S a).π := by
  induction a with
  | zero => exact inferInstanceAs (Smooth (𝟙 S))
  | succ n ih => exact smooth_prod (X := pline S) (Y := probe S n)

instance isProper_probe : IsProper (probe S a).π :=
  power_property (@IsProper) inferInstance _

set_option maxHeartbeats 800000 in
lemma rdim_probe (x : (probe S a).X) : (probe S a).π.rdim x = a := by
  induction a with
  | zero => exact rdim_base x
  | succ n ih =>
    change ((pline S).prod (probe S n)).π.rdim x = _
    erw [rdim_prod, ih, rdim_pline, Nat.add_comm]

section
variable (S a)

lemma thomPair_plineZero [IsLocallyNoetherian S] :
    ThomPair (plineZero S) (plineZero S).offImm 1 :=
  thomPair_section _ rdim_pline

lemma thomPair_probeZero [IsLocallyNoetherian S] :
    ThomPair (probeZero S a) (probeZero S a).offImm a :=
  thomPair_section _ rdim_probe

instance : IsClosedImmersion (plineZero S).hom :=
  isClosedImmersion_section _

instance : IsClosedImmersion (probeZero S a).hom :=
  isClosedImmersion_section _


end

@[reassoc (attr := simp)]
lemma probeZero_proj (m : Fin a) :
    probeZero S a ≫ (pline S).powerProj m = plineZero S :=
  powerLift_proj ..

lemma probeZero_succ :
    probeZero S (a+1) = pair (plineZero S) (probeZero S a) := by
  refine power_ext (Fin.cases ?_ ?_)
  · erw [probeZero_proj, powerProj_zero, pair_fst]
  · intro i
    erw [probeZero_proj, powerProj_succ, pair_snd_assoc, probeZero_proj]

variable (X : SFT S) {Y : SFT S}

def plineMk (v : Γ(X.X, ⊤)) : X ⟶ pline S :=
  ⟨ProjectiveLine.mk 0 X.π v, ProjectiveLine.mk_π ..⟩

lemma plineMk_injective : Function.Injective X.plineMk := by
  intro _ _ h
  exact ((ProjectiveLine.mk_inj ..).mp (congrArg Hom.hom h)).2

lemma plineMk_zero :
    X.plineMk 0 = X.toBase ≫ plineZero S :=
  Hom.ext (ProjectiveLine.comp_center 0 X.π).symm

@[reassoc]
lemma comp_plineMk (f : Y ⟶ X) (v) :
    f ≫ X.plineMk v = Y.plineMk (f.hom.appTop v) := by
  apply Hom.ext
  change _ ≫ ProjectiveLine.mk _ _ _ = _
  rw [ProjectiveLine.comp_mk, f.over]
  rfl

/-- Map to the probe, using equations. -/
def probeMk (v : Fin a → Γ(X.X, ⊤)) : X ⟶ probe S a :=
  powerLift fun m => X.plineMk (v m)

@[reassoc (attr := simp)]
lemma probeMk_proj (v) (m : Fin a) :
    X.probeMk v ≫ (pline S).powerProj m = X.plineMk (v m) :=
  powerLift_proj ..

lemma probeMk_injective : Function.Injective (X.probeMk (a := a)) := by
  intro v w h
  funext i
  apply plineMk_injective
  rw [← probeMk_proj, h, probeMk_proj]

lemma probeMk_zero :
    X.probeMk 0 = X.toBase ≫ probeZero S a := by
  apply power_ext
  simp [plineMk_zero]

lemma comp_probeMk (f : Y ⟶ X) (v : Fin a → _) :
    f ≫ X.probeMk v = Y.probeMk (fun m => f.hom.appTop (v m)) := by
  apply power_ext
  simp [comp_plineMk]

lemma comp_probeMk_eq_zero (f : Y ⟶ X) (v : Fin a → _) :
    f ≫ X.probeMk v = Y.toBase ≫ probeZero S a ↔
    ∀ m, f.hom.appTop (v m) = 0 := by
  rw [comp_probeMk, ← probeMk_zero, Y.probeMk_injective.eq_iff, funext_iff]
  rfl

end AlgebraicGeometry.SFT

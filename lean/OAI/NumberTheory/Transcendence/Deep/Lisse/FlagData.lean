module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Packet
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Core

/-!
# Arithmetic stability of the flag (interface)

For compatibility with a probe we want complex loops as well as
the chosen section of absolute Galois. The flag should be stable
and its T-action purely Galois. Under these conditions we build
the `TraceRep`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET
open MumfordTate.M MumfordTate.L Matrix Groups

variable {B : Base} {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T]

/-- Archimedean monodromy, flag stability and Galois T-action. -/
structure FlagData (P : Probe B U F T) (K : TraceKit B.line B.a)
    (rhoC : K.Γ →* GL (U ⊕ F ⊕ T) ZHat) where
  continuous_rhoC : Continuous rhoC
  arch : B.Loop → K.Γ
  rhoC_arch (p) : rhoC (arch p) = GeneralLinearGroup.map (algebraMap ℤ _) (P.mon p)
  gal_arch (p) : K.gal (arch p) = 1
  flag (g) : IsFlag (rhoC g).val
  ker (g) : K.gal g = 1 → tblock (rhoC g).val = 1

namespace FlagData

variable {P : Probe B U F T} {K : TraceKit B.line B.a}
  {rhoC : K.Γ →* GL (U ⊕ F ⊕ T) ZHat}
  (D : FlagData P K rhoC)

def rhoT : K.Γ →* GL T ZHat where
  toFun g := (D.flag g).tgl
  map_one' := ((D.flag _).tgl_congr .gl_one (map_one _)).trans (IsFlag.tgl_one _)
  map_mul' g k := (IsFlag.tgl_congr _ _ (map_mul ..)).trans ((D.flag g).tgl_mul (D.flag k))

theorem rhoT_eq (g : K.Γ) : D.rhoT g = D.rhoT (K.sectionGal (K.gal g)) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact Units.ext (D.ker _ (by simp))

/-- Galois representation on the dual T-block. -/
def rho : GQ →* GL T ZHat := glDual.comp (D.rhoT.comp K.sectionGal)

theorem rho_gal (g : K.Γ) : D.rho (K.gal g) = glDual (D.flag g).tgl :=
  congrArg glDual (D.rhoT_eq g).symm

theorem rho_section (σ : GQ) : D.rho σ = glDual (D.flag (K.sectionGal σ)).tgl := rfl

theorem continuous_rho : Continuous D.rho := by
  rw [(K.continuous_gal.isClosedMap.isQuotientMap K.continuous_gal
    (Function.RightInverse.surjective K.gal_sectionGal)).continuous_iff]
  simp_rw [Function.comp_def, rho_gal]
  obtain ⟨hp, hn⟩ := Units.continuous_iff.mp D.continuous_rhoC
  exact Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j => hn.matrix_elem (.inr (.inr j)) (.inr (.inr i)),
     continuous_matrix fun i j => hp.matrix_elem (.inr (.inr j)) (.inr (.inr i))⟩

def rhoE : K.Γ →* GL (F ⊕ T) ZHat where
  toFun g := (D.flag g).extGL
  map_one' := ((D.flag _).extGL_congr .gl_one (map_one _)).trans (IsFlag.extGL_one _)
  map_mul' g k := (IsFlag.extGL_congr _ _ (map_mul ..)).trans ((D.flag g).extGL_mul (D.flag k))

theorem continuous_rhoE : Continuous D.rhoE := by
  obtain ⟨hp, hn⟩ := Units.continuous_iff.mp D.continuous_rhoC
  exact Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j => hn.matrix_elem (.inr j) (.inr i),
     continuous_matrix fun i j => hp.matrix_elem (.inr j) (.inr i)⟩

variable {A : Periods B (U ⊕ F ⊕ T)} {s : ℂ} {η : U ⊕ F ⊕ T → PowerSeries ℚ}
  (H : P.Complete A s η)

/-- Extension representation. -/
abbrev rep : TraceRep H.core D.rho where
  toTraceKit := K
  rho := D.rhoE
  continuous_rho := D.continuous_rhoE
  rho₂₁ g := (D.flag g).extGL₂₁
  rho₂₂ g := by rw [D.rho_gal]; exact (D.flag g).extGL₂₂
  arch := D.arch
  rho_arch p := (D.flag _).extGL_congr
    ((H.valid.flag p).gl_map _) (D.rhoC_arch p)
  gal_arch := D.gal_arch

theorem rep_rho (g) : (D.rep H).rho g = (D.flag g).extGL := rfl

variable (m : ℕ) [NeZero m]

theorem rhoMod_eq (g) :
    (D.rep H).rhoMod m g = ((D.flag g).gl_map (ZHat.mod m)).extGL := rfl

theorem rhoMod_eq_one (g)
    (h : GeneralLinearGroup.map (ZHat.mod m) (rhoC g) = 1) :
    (D.rep H).rhoMod m g = 1 :=
  (D.rhoMod_eq H m g).trans ((IsFlag.extGL_congr _ .gl_one h).trans (IsFlag.extGL_one _))

theorem read_dot (g) (v : U ⊕ F ⊕ T → ZMod m) (w : F ⊕ T → ZMod m) :
    readVec ((GeneralLinearGroup.map (ZHat.mod m) (rhoC g)).val *ᵥ v)
      ⬝ᵥ (((D.rep H).rhoMod m g).val *ᵥ w)
      = readVec v ⬝ᵥ w := by
  rw [← ((D.flag g).gl_map (ZHat.mod m)).reader, rhoMod_eq, ← dotProduct_mulVec, mulVec_mulVec,
    Units.inv_mul, one_mulVec]

end FlagData
end OAI.NumberTheory.Transcendence.MeasureET

module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.TraceKit
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark
public import OAI.NumberTheory.Transcendence.MumfordTate.F.FAppend
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET

open Curves MumfordTate.L Matrix Filter

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]


/-- Arithmetic representation on E. It extends complex monodromy
and recovers the given representation on the top quotient. -/
structure TraceRep (C : Core T F) (ρ : GQ →* GL T ZHat)
    extends TraceKit C.line C.a where
  rho : Γ →* GL (F ⊕ T) ZHat
  continuous_rho : Continuous rho
  rho₂₁ (γ) : (rho γ).val.toBlocks₂₁ = 0
  rho₂₂ (γ) : (rho γ).val.toBlocks₂₂ = (ρ (gal γ)).val
  /-- Finite-path image of a loop. -/
  arch : C.Loop → Γ
  rho_arch (p) : rho (arch p) = GeneralLinearGroup.map (algebraMap ℤ _) (C.M p)
  gal_arch (p) : gal (arch p) = 1

namespace TraceKit

variable {L : Line ℚ} {a : ℚ} (K : TraceKit L a)

/-- Complex anchor point. -/
abbrev baseC := TracePt.rat ℂ K.ha

def complex : K.base.Hom K.baseC :=
  ⟨algebraMap qbar ℂ, map_ratCast _ a⟩

def startC : K.Arrow K.baseC := K.changePt K.complex K.start

variable {K} {I : Type} {act : K.Γ →* Equiv.Perm I} {A : Cover L}

abbrev SheetTrace.baseC (t : K.SheetTrace act A) := t.atPath K.startC

end TraceKit


namespace TraceRep

variable {C : Core T F} {ρ : GQ →* GL T ZHat} (R : TraceRep C ρ)
variable {I : Type}

/-- Finite-level action. -/
abbrev rhoMod (m : ℕ) [NeZero m] :=
  (GeneralLinearGroup.map (ZHat.mod m)).comp R.rho

/-- Action factors through some level (E with radicals) prime to q. -/
def FactorsAway (q : ℕ) (act : R.Γ →* Equiv.Perm I) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (n : ℕ) (_ : NeZero n), q.Coprime m ∧ q.Coprime n ∧
    ∀ γ, R.rhoMod m γ = 1 → R.rootAct n γ = 1 →
      (∀ ζ : qbar, ζ ^ n = 1 → R.gal γ ζ = ζ) → act γ = 1

/-- Equivariant label assignment. -/
def Labels (m : ℕ) [NeZero m] (act : R.Γ →* Equiv.Perm I)
    (label : I → F ⊕ T → ZMod m) : Prop :=
  ∀ γ i, label (act γ i) = (R.rhoMod m γ).val *ᵥ label i

structure PacketCover (m : ℕ) [NeZero m] (act : R.Γ →* Equiv.Perm I)
    (label : I → F ⊕ T → ZMod m) where
  A : Cover C.line
  trace : R.SheetTrace act A
  mark : Mark C m A
  label_sheet (i : I) : mark.label (trace.baseC i) = label i
  mon (g : Path C.anchor C.anchor) (i j : I) :
    C.Along A g (trace.baseC i) (trace.baseC j) →
      j = act (R.arch (.mk g)) i

open scoped LaurentSeries

/-- Compatibility under evaluation of the marking idempotents;
in use, at Gauss. -/
structure PacketCover.Agrees {p n : ℕ} [Fact p.Prime] {R : TraceRep C ρ}
    {act : R.Γ →* Equiv.Perm I} {label : I → F ⊕ T → ZMod (p ^ n)}
    (P : R.PacketCover (p ^ n) act label)
    {y : TracePt C.line} (ev : ℚ⸨X⸩ → y.Ω) (decays : ℚ⸨X⸩ → Prop)
    (read : R.Arrow y → F ⊕ T → ℤ_[p]) : Prop where
  good (r j) : decays ((P.mark.J r).coord P.A.basis j)
  eq (r) (g : R.Arrow y) (i : I) :
    ∑ j, ev ((P.mark.J r).coord P.A.basis j) * (P.trace.atPath g i).val (P.A.basis j) =
      if (fun k => PadicInt.toZModPow n (read g k)) ⬝ᵥ label i = r then 1 else 0

def HasPackets {p : ℕ} [Fact p.Prime] {y : TracePt C.line} (ev : ℚ⸨X⸩ → y.Ω)
    (decays : ℚ⸨X⸩ → Prop) (read : R.Arrow y → F ⊕ T → ℤ_[p]) : Prop :=
  ∃ s ∈ (cofinite : Filter Nat.Primes),
    ∀ (n : ℕ) (I : Type) [Finite I] (act : R.Γ →* Equiv.Perm I) label, IsLocallyConstant act →
    R.Labels (p ^ n) act label →
      ∃ P : R.PacketCover (I := I) (p ^ n) act label,
        P.Agrees ev decays read ∧
        ∀ q ∈ s, R.FactorsAway q.val act → MumfordTate.F.GoodModel C.toBase P.A q.val

variable (m : ℕ) [NeZero m]

theorem locallyConstant_rhoMod : IsLocallyConstant (R.rhoMod m) := by
  have : Continuous (GeneralLinearGroup.map (n := F ⊕ T) (ZHat.mod m)) :=
    Units.continuous_map (continuous_id.matrix_map (ZHat.continuous_mod m))
  exact (IsLocallyConstant.iff_continuous _).mpr (this.comp R.continuous_rho)

theorem rhoMod₂₁ (γ) : (R.rhoMod m γ).val.toBlocks₂₁ = 0 := by
  change ((R.rho γ).val.toBlocks₂₁).map (ZHat.mod m) = _
  rw [R.rho₂₁]
  ext; simp

theorem rhoMod₂₂ (γ) : (R.rhoMod m γ).val.toBlocks₂₂ =
    (GeneralLinearGroup.map (ZHat.mod m) (ρ (R.gal γ))).val := by
  change ((R.rho γ).val.toBlocks₂₂).map (ZHat.mod m) = _
  rw [R.rho₂₂]
  rfl

theorem rhoMod_arch (p) : R.rhoMod m (R.arch p) = C.Mn m p := by
  unfold rhoMod
  rw [MonoidHom.comp_apply, R.rho_arch]
  ext i j
  change ZHat.mod m (algebraMap ℤ _ _) = algebraMap ℤ _ _
  simp

end TraceRep
end OAI.NumberTheory.Transcendence.MeasureET

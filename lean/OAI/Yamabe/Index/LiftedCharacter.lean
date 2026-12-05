module

public import OAI.Yamabe.Index.ClutchingGroup
public import OAI.Yamabe.Index.RealCharacters
public import OAI.Yamabe.Index.SymbolModel
public import OAI.Yamabe.Index.SymbolData

namespace OAI

/-!
# Detecting equivalence via target characters

The joint clutch and symbol rely only on one representation of U —
that on the target. Thus equality of its character suffices.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Index.Character

open Monopole

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Characterization of the dependence of both clutches and symbol on target representation. -/
def RealizesCharacter {α : Type} (w : α → U) (src : α → (E ≃L[ℝ] E))
    (tgt : α → (F ≃L[ℝ] F)) (sig : E4 → E →L[ℝ] F)
    (χ : U → ℝ) : Prop :=
  ∃ (τ : Representation ℝ U F) (b : E ≃L[ℝ] F),
    Representation.IsSemisimpleRepresentation τ ∧
    (∀ g, LinearMap.trace ℝ F (τ g) = χ g) ∧
    (∀ t x, b (src t x) = τ (diag (w t)) (b x)) ∧
    (∀ t y, tgt t y = τ (w t) y) ∧
    (∀ (r : ℝ) u x, sig (r • unitVec u) x = r • τ (negSpin u) (b x))

def ModelCharacter (m : SymbolModel E F) (χ : U → ℝ) : Prop :=
  RealizesCharacter clutch m.sourceAction m.targetAction m.symbol χ

variable {G H : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
variable {χ χ' : U → ℝ}

lemma RealizesCharacter.matching {α : Type} {w : α → U}
    {src : α → (E ≃L[ℝ] E)} {tgt : α → (F ≃L[ℝ] F)} {sig : E4 → E →L[ℝ] F}
    {src' : α → (G ≃L[ℝ] G)} {tgt' : α → (H ≃L[ℝ] H)} {sig' : E4 → G →L[ℝ] H}
    (h : RealizesCharacter w src tgt sig χ) (h' : RealizesCharacter w src' tgt' sig' χ') (eqn : χ = χ') :
    ∃ (a : E ≃L[ℝ] G) (c : F ≃L[ℝ] H),
      (∀ v x, sig' v (a x) = c (sig v x)) ∧
      (∀ t x, src' t (a x) = a (src t x)) ∧
      (∀ t y, tgt' t (c y) = c (tgt t y)) := by
  obtain ⟨τ,b,ss,tr,h₁,h₂,h₃⟩ := h
  obtain ⟨τ',b',ss',tr',h₁',h₂',h₃'⟩ := h'
  obtain ⟨e, he⟩ := detect τ τ' ss ss' fun g => by rw [tr, tr', eqn]
  let c := e.toContinuousLinearEquiv
  let a := b.trans (c.trans b'.symm)
  have ha (x) : b' (a x) = c (b x) := b'.apply_symm_apply _
  change ∀ g x, c (τ g x) = τ' g (c x) at he
  refine ⟨a,c,fun v x => ?_,fun t x => ?_,fun t y => ?_⟩
  · obtain ⟨r,u,rfl⟩ := polar v
    rw [h₃', h₃, ha, map_smul, he]
  · apply b'.injective
    rw [h₁', ha, ha, h₁, he]
  · rw [h₂', h₂, he]

variable {m : SymbolModel E F} {n : SymbolModel G H}

lemma ModelCharacter.test (h : ModelCharacter m χ) (h' : ModelCharacter n χ') (eqn : χ = χ') :
    m.Test n :=
  RealizesCharacter.matching h h' eqn

lemma ModelCharacter.prod (h : ModelCharacter m χ) (h' : ModelCharacter n χ') :
    ModelCharacter (m.prod n) (χ + χ') := by
  obtain ⟨τ,b,ss,tr,h₁,h₂,h₃⟩ := h
  obtain ⟨τ',b',ss',tr',h₁',h₂',h₃'⟩ := h'
  refine ⟨τ.prod τ', b.prodCongr b', product _ _ ss ss', fun g => ?_,
    fun t x => Prod.ext (h₁ t x.1) (h₁' t x.2),
    fun t x => Prod.ext (h₂ t x.1) (h₂' t x.2),
    fun r u x => Prod.ext (h₃ r u x.1) (h₃' r u x.2)⟩
  rw [Pi.add_apply, ← tr, ← tr']
  exact LinearMap.trace_prodMap' _ _

lemma ModelCharacter.dbl (h : ModelCharacter m χ) : ModelCharacter (m.prod m) (dbl χ) := h.prod h

end Yamabe.Index.Character

end
end OAI

namespace OAI

/-! Reading characters via lift. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Index.Character

open Monopole Dirac
open scoped NormedInstances Quaternion
local notation "tr" => LinearMap.trace ℝ _

variable (k : K)

def lift (g : U) : CoveringGaugeGroup := CoveringGaugeGroup.mk (fun i => ev (k i) g) 1

def together (g : U) : SpinGaugeGroup :=
  SpinGaugeGroup.proj ((ev (-1) g, g.2), GaugeGroup.proj (lift k g))

lemma together_one : together k 1 = 1 := by
  simp only [together, lift, map_one, CoveringGaugeGroup.mk_one, Prod.snd_one]
  exact map_one _

lemma together_mul (g h : U) : together k (g*h) = together k g * together k h := by
  have eq : lift k (g*h) = lift k g * lift k h :=
    CoveringGaugeGroup.ext (by simp [lift]) (by simp [lift])
  simp only [together, eq, map_mul, Prod.snd_mul]
  rw [← map_mul SpinGaugeGroup.proj]
  rfl

lemma together_negSpin (u : Sp1) : together k (negSpin u) = SpinGaugeGroup.spin (1,u) := by
  simp [together, lift, CoveringGaugeGroup.mk_one]
  rfl

lemma quat_together (g : U) (x : E4) :
    E4.quat (SpinGaugeGroup.rotRep (together k g) x) =
      (g.2 : ℍ) * E4.quat x * star (ev (-1) g : ℍ) := by
  simp [together, SpinGaugeGroup.rotRep, Spin4.quat_rot]

lemma diag_eq (g : U) : diag g = negSpin (ev (-1) g * g.2⁻¹) * g :=
  Prod.ext (one_mul g.1).symm (inv_mul_cancel_right (ev (-1) g) g.2).symm

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (r : SymbolData E F)

/-- Character computation obligation. -/
structure HasTargetCharacter (χ : U → ℝ) : Prop where
  src (u : Sp1) (x : E) : r.ρ (SpinGaugeGroup.spin (1,u)) x = x
  trace (g : U) : tr (r.τ (together k g)).toLinearMap = χ g

variable [FiniteDimensional ℝ F]

def rep : Representation ℝ U F where
  toFun g := (r.τ (together k g)).toLinearMap
  map_one' := by rw [together_one, map_one]; rfl
  map_mul' _ _ := by rw [together_mul, map_mul]; rfl

lemma rep_ss : Representation.IsSemisimpleRepresentation (rep k r) := by
  let B : LinearMap.BilinForm ℝ F :=
    LinearMap.toContinuousLinearMap.symm.toLinearMap ∘ₗ r.h.toLinearMap
  apply orthogonal _ B (r.adj.gram'.symm)
  · intro x hx
    by_contra ne
    exact (r.adj.gram'.pos ne).ne' hx
  · intro g
    exact r.adj.iso' _

def base : E ≃L[ℝ] F :=
  .equivOfInverse (r.σ (unitVec 1)) (-r.ς (unitVec 1))
    (fun _ => by simp [r.cliff _])
    (fun _ => by simp [r.cliff' _])

variable {r k} {χ : U → ℝ}

omit [FiniteDimensional ℝ F] in
lemma HasTargetCharacter.srcDiag (h : HasTargetCharacter k r χ) (g : U) (x : E) :
    base r (r.ρ (together k g) x) = rep k r (diag g) (base r x) := by
  have rot : SpinGaugeGroup.rotRep (together k (diag g)) (unitVec 1) = unitVec 1 := by
    apply E4.quat.injective
    rw [quat_together, ev_diag]
    simp [diag, unitVec]
  have src : r.ρ (together k (diag g)) x = r.ρ (together k g) x := by
    rw [diag_eq, together_mul, together_negSpin, map_mul]
    exact h.src _ _
  have a := r.adj.equiv (together k (diag g)) (unitVec 1) x
  rw [rot, src] at a
  exact a

omit [FiniteDimensional ℝ F] in
lemma HasTargetCharacter.sig (h : HasTargetCharacter k r χ) (a : ℝ) (u : Sp1) (x : E) :
    r.σ (a • unitVec u) x = a • rep k r (negSpin u) (base r x) := by
  have rot : SpinGaugeGroup.rotRep (together k (negSpin u)) (unitVec 1) = unitVec u := by
    apply E4.quat.injective
    rw [quat_together, ev_negSpin]
    simp [unitVec, negSpin]
  have b := r.adj.equiv (together k (negSpin u)) (unitVec 1) x
  rw [rot, show r.ρ (together k (negSpin u)) x = x by rw [together_negSpin, h.src]] at b
  rw [map_smul, smul_apply, b]
  rfl

lemma HasTargetCharacter.pattern (h : HasTargetCharacter k r χ) {α : Type} (w : α → U)
    (a : α → SpinGaugeGroup)
    (ha : ∀ t, together k (w t) = a t) :
    RealizesCharacter w (fun t => r.ρ (a t)) (fun t => r.τ (a t)) r.σ χ := by
  obtain rfl : a = fun t => together k (w t) := (funext ha).symm
  exact ⟨rep k r, base r, rep_ss k r, h.trace, fun t => h.srcDiag (w t),
    fun _ _ => rfl, h.sig⟩

end Yamabe.Index.Character

end

end OAI

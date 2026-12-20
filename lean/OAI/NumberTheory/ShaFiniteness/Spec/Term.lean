module

public import OAI.NumberTheory.ShaFiniteness.Spec.Lifts
public import OAI.NumberTheory.ShaFiniteness.Spec.Stage
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Table rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

/-- A term (row of the table in the seed specialization). -/
structure Term (E : Geo) where
  T : Twist E
  hor : Pt
  ver : Pt

namespace Term

variable {E : Geo} {u : Param} {K L : Amb} {q : Nat.Primes}

variable (t : Term E)

/-- Argument indexed by an ambient lift of the branch. -/
def arg (g : AutC) : Pt := t.ver - t.T.twist g⁻¹ t.hor

def z [NumberField K] (σ : Gal(K/ℚ)) : Pt := t.arg (above σ)

structure Proper (u : Param) (Z : Set Pt) (K : Amb) (i : u.Index) (t : Term E) : Prop where
  ver : t.T.Defined K t.ver
  height (g) : height E (t.arg g) ≤ u.allowance i
  used (g) : u.lvl i • t.arg g ∈ Z

def Over (L : Amb) : Prop := t.T.Defined L t.hor

variable {t}

lemma Over.mono (h : t.Over L) (hle : L ≤ K) : t.Over K :=
  Twist.Defined.mono h hle

lemma Over.alg [NumberField L] (h : t.Over L) : t.hor ∈ Algebraic E :=
  Twist.Defined.algebraic h

variable [NumberField K]

omit [NumberField K] in
lemma Over.twist [IsGalois ℚ K] (h : t.Over K) (g : AutC) :
    t.T.Defined K (t.T.twist g t.hor) :=
  Ram.map_of_normal (K:=K) g ▸ Twist.Defined.twist h g

lemma Over.mem [IsGalois ℚ K] (h : t.Over K) {Z : Set Pt} {i}
    (hp : Proper u Z K i t) (σ : Gal(K/ℚ)) :
    t.z σ ∈ Defined E K :=
  hp.ver.sub (h.twist _)

lemma Over.lift (h : t.Over K) {σ : Gal(K/ℚ)} {g} (hg : Covers g σ) :
    t.z σ = t.arg g :=
  congrArg _ ((covers_above σ).inv.twist hg.inv h)

/-- Variation within an inertia component requires ramification of
the horizontal field for this term. -/
lemma Over.movement (h : t.Over L) (hle : L ≤ K)
    {σ τ : Gal(K/ℚ)} (e : Pad q)
    (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    ∃ g ∈ inertia e, ¬ Fixes g L := by
  obtain ⟨g,hg,hc⟩ := lift_inertia hi
  refine ⟨g,hg,fun hf => hne ?_⟩
  have cv := hc.mul (covers_above τ)
  rw [inv_mul_cancel_right] at cv
  rw [(h.mono hle).lift cv, arg, mul_inv_rev, Twist.twist_mul, h g⁻¹ hf.inv]
  rfl

end Term
end OAI.NumberTheory.ShaFiniteness.Spec

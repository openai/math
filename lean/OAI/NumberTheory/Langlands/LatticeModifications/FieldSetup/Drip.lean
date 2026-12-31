module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms

/-!
# Brush ratios determined by offset

If input plates are related by an offset and have matching degree,
their trajectory real bases share a common right factor; this cancels
out in the ratios used by the engine. Finite components agree.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Matrix Period Engine Digit Multiplicative
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}


namespace Helichrome

def light (a : S.QuakeShape) (d : S.Dial) (g : Offset S.n F) : ∀ b, GL (S.Idx b) ℝ
  | none => (S.infinityW (MGL.split _ _ (ofAdd (d.bias a.step)) * Offset.adel g) *
      swell _ (ofAdd d.mainScale))⁻¹
  | some i => (swell _ (ofAdd (d.auxR i)))⁻¹

lemma continuous_light (a : S.QuakeShape) (d : S.Dial) (b) :
    Continuous (fun g => light a d g b) := by
  cases b
  · exact ((S.continuous_infinityW.comp
      (continuous_const.mul Offset.continuous_adel)).mul continuous_const).inv
  · exact continuous_const

variable {s t : Bool}

private def common (X : l.Plate a s) :=
  MGL.split _ _ (ofAdd (-(logDet X.h).toAdd + logP p * X.degree)) * X.h

private def base (X : l.Plate a s) : ∀ b, GL (S.Idx b) ℝ
  | none => (S.infinityW (common X))⁻¹
  | some _ => 1

open Scope.Plate

variable {X : l.Plate a s} {Y : l.Plate a t} {g : Offset S.n F}

private lemma ratio (e : Y.h = X.h * Offset.adel g)
    (h : Y.degree = X.degree) (d : S.Dial) (b) :
    (Y.traj d b).Λ.real = light a d g b * base X b := by
  cases b
  · have log : logDet (Offset.adel g) = 1 := g.property
    have rhs : Y.adjusted d =
        common X * (MGL.split _ _ (ofAdd (d.bias a.step)) * Offset.adel g) := by
      rw [adjusted, adjust, e, map_mul logDet, log, mul_one, h,
        ofAdd_add, map_mul, common, ← mul_assoc, mul_assoc _ _ X.h,
        (split_commute _ X.h).eq, ← mul_assoc, mul_assoc]
    change (Y.mainΛ d).real = _
    rw [main_real, rhs, map_mul, swell_comm, mul_assoc, _root_.mul_inv_rev]
    rfl
  · rw [base, mul_one]
    exact aux_real ..

variable [HaveRep]

private lemma prime (e : Y.h = X.h * Offset.adel g) (q : Nat.Primes) :
    S.Wp q Y.h = S.Wp q X.h := by
  apply S.Wp_congr _ S.rep.split
  intro v
  have : MGL.eval v.val.toPlace (Offset.adel g) = 1 := rfl
  rw [e, map_mul, this, mul_one]

private lemma anchor (e : Y.h = X.h * Offset.adel g) (b) :
    Y.ref b = X.ref b := by
  cases b
  · exact prime e _
  · rfl

private lemma finite (e : Y.h = X.h * Offset.adel g) (d d' : S.Dial) (b) (q : Nat.Primes) :
    (Y.traj d b).Λ.fin q = (X.traj d' b).Λ.fin q := by
  cases b
  · exact (main_fin Y d q).trans ((congrArg (· * _) (prime e q)).trans
      (main_fin X d' q).symm)
  · exact (aux_fin ..).trans (aux_fin ..).symm

end Helichrome


namespace Tray

open Helichrome
variable {G : Garland a ss ι} {M : Marks a} (r : Tray G M)

private def delta (g : Offset S.n F) (i : r.pan.Rows) := if i.1 then g else 1

def colors (g : Offset S.n F) : r.pan.Hues :=
  let v i := light a (r.dial i) (r.delta g i) r.pan.k
  fun i j => (v i * (v j)⁻¹).val

lemma continuous_colors (i j) : Continuous (fun g => r.colors g i j) := by
  have hd i : Continuous (fun g => r.delta g i) := by
    unfold delta
    split
    · exact continuous_id
    · exact continuous_const
  have hc i := (continuous_light a (r.dial i) r.pan.k).comp (hd i)
  exact Units.continuous_val.comp ((hc i).mul (hc j).inv)

namespace Aligned

variable {r} {X : G.Plates l} {g : Offset S.n F} (h : r.Aligned X g)
include h

private lemma aligned (i) :
    (X (r.tag i)).h = (X (r.tag (left _))).h * Offset.adel (r.delta g i) ∧
    (X (r.tag i)).degree = (X (r.tag (left _))).degree := by
  rcases i with ⟨_|_,h'⟩
  · exact ⟨by simp [delta, Engine.left],rfl⟩
  · exact h (le_antisymm (Bool.le_true _) h')

lemma arch (i j) :
    ((r.inputs X i).Λ.real * (r.inputs X j).Λ.real⁻¹).val = r.colors g i j := by
  have real k : (r.inputs X k).Λ.real = _ :=
    ratio (h.aligned k).1 (h.aligned k).2 (r.dial k) r.pan.k
  rw [real, real, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  rfl


variable [HaveRep]

lemma rung (i n) :
    (X (r.tag (left _))).rung r.pan.k n = (X (r.tag i)).rung r.pan.k n := by
  simp [Scope.Plate.rung, anchor (h.aligned i).1]

lemma away (i j q) [Fact (Nat.Prime q)] :
    (r.inputs X i).Λ.fin q = (r.inputs X j).Λ.fin q := by
  have step k : (r.inputs X k).Λ.fin q = (r.inputs X (left _)).Λ.fin q :=
    Helichrome.finite (h.aligned k).1 (r.dial k) (r.dial (left _)) _ ⟨q,Fact.out⟩
  exact (step i).trans (step j).symm

end Aligned
end Tray
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

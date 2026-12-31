module

public import OAI.RepresentationTheory.Langlands.SCusp.Flick
public import OAI.NumberTheory.Langlands.SmRep.Fixed
public import Mathlib.Topology.Instances.Matrix

/-!
# Projection to residue-character eigenspaces
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

variable {π : SmRep (GP n K)}

def StrictFixed (w : n → ℝ) (t : ℝ) (v : π) : Prop :=
  ∀ ⦃g⦄, Leap w t g 0 → π.ρ g v = v

def Ringing (p : Pulse (resField K)) (w : n → ℝ) (t : ℝ)
    (Y : M n (resField K)) (v : π) : Prop :=
  ∀ ⦃g a⦄, Leap w t g a → π.ρ g v = flick p Y a • v

variable {w : n → ℝ} {t : ℝ} {v : π} {a : M n (resField K)} {g h : GP n K}

lemma StrictFixed.eq (hv : StrictFixed w t v) (ht : 0 < t)
    (hg : Leap w t g a) (hh : Leap w t h a) : π.ρ g v = π.ρ h v := by
  have k := Leap.mul ht (hg.inv ht) hh
  rw [neg_add_cancel] at k
  simpa only [← π.ρ_mul,mul_inv_cancel_left] using (congrArg (π.ρ g) (hv k)).symm

namespace Dapple

variable (ht : 0 < t)

def up (x : tray w t (resField K)) := (Leap.lift ht x.property).choose

lemma step (x : tray w t (resField K)) : Leap w t (up ht x) x.val :=
  (Leap.lift ht x.property).choose_spec

variable (p : Pulse (resField K))

def beam (Y : tray w (-t) (resField K)) (v : π) : π :=
  ∑ x : tray w t (resField K), flick p (-x.val) Y.val • π.ρ (up ht x) v

variable (hv : StrictFixed w t v)
include hv

lemma beam_eigen (Y : tray w (-t) (resField K)) :
    Ringing p w t Y.val (beam ht p Y v) := by
  intro g a hg
  rw [beam,map_sum,Finset.smul_sum]
  let b : tray w t (resField K) := ⟨a,hg.film.ready⟩
  refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun x => ?_
  rw [map_smul, ← π.ρ_mul, hv.eq ht (Leap.mul ht hg (step ht x)) (step ht (b+x)),
    smul_smul, flick_swap p (-x.val), flick_swap p (-((Equiv.addLeft b) x).val),
    ← flick_add]
  rw [show a + -((Equiv.addLeft b) x).val = -x.val by
    change a + -(a + _) = _
    abel]
  rfl

lemma beam_keeps (Y : tray w (-t) (resField K))
    (hg : Leap w t g a) {c : ℂ} (he : π.ρ g v = c • v) :
    π.ρ g (beam ht p Y v) = c • beam ht p Y v := by
  rw [beam,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have k := Leap.mul ht (step ht x) hg
  rw [add_comm] at k
  rw [map_smul, ← π.ρ_mul, hv.eq ht (Leap.mul ht hg (step ht x)) k,
    π.ρ_mul, he, map_smul,smul_comm]

lemma energy :
    (∑ Y : tray w (-t) (resField K), beam ht p Y v) =
      (Fintype.card (tray w (-t) (resField K)) : ℂ) • v := by
  unfold beam
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : tray w t (resField K))]
  · have e := hv (step ht (0 : tray w t (resField K)))
    simp [e,flick,p.zero,Nat.cast_smul_eq_nsmul]
  · intro x _ hn
    have ne : -x.val ≠ 0 := neg_ne_zero.mpr (fun h => hn (Subtype.ext h))
    have hx : Ready w t x.val := x.property
    rw [← Finset.sum_smul,flick_sum p hx.neg (neg_neg t).symm ne,zero_smul]
  · simp

lemma extracted {V : Type} [AddCommGroup V] [Module ℂ V]
    (l : π →ₗ[ℂ] V) (hl : l v ≠ 0) :
    ∃ Y : tray w (-t) (resField K), l (beam ht p Y v) ≠ 0 := by
  by_contra! hn
  have e := congrArg l (energy ht p hv)
  rw [map_sum,map_smul,Finset.sum_eq_zero (fun Y _ => hn Y)] at e
  exact smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hl e.symm

end Dapple
end OAI.RepresentationTheory.Langlands.SCusp

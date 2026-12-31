module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Shelving

/-!
# Fiscal law for shifts

Inclusion under a nonnegative scalar shift preserves fees increased by
at most this amount. If increased exactly, the inverse image and direct
image both match.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic Budget
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {X : Wire g}

namespace Register
open Pillar (addC)

variable (p : Register U g S X)

def pull (t : ℝ) (F : Plate g X) : Plate g X :=
  fun i => (tau ((p.acct i).stall.width * t) _).pull (F i)

def push (t : ℝ) (E : Plate g X) : Plate g X :=
  fun i => (tau ((p.acct i).stall.width * t) _).push (E i)

lemma pre_pull (t : ℝ) (F : Plate g X) :
    p.pre (p.pull t F) = p.crate.pull t (p.pre F) := by
  funext i
  change (Mor.pull _ ((tau _ _).pull (F i))) = _
  rw [← Mor.seq_pull, ← tau_nat, Mor.seq_pull]; rfl

variable {p} {a b : S → ℝ} {E F : Plate g X} {t r : ℝ}


lemma Fiscal.kill (h : p.Fiscal r) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (le : b ≤ addC a t) (e : p.Pays a E) (f : p.Full b F) :
    p.money.pays (fun i => gap (p.push t E i) (F i)) 0 := by
  simp only [push, Mor.gap_gc]
  apply h.limit (F := p.pull t F)
  rw [pre_pull]
  exact (p.crate.adjoint _ _ _).mp
    (Crate.Full.spans f _ ((Crate.Pays.push e ha ht).anti le))

lemma Fiscal.pull (h : p.Fiscal r) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (room : p.crate.Room (addC a t))
    (e : p.Full a E) (f : p.Pays (addC a t) F) :
    p.money.pays (fun i => gap (p.pull t F i) (E i)) 0 := by
  apply h.spans e
  rw [Pays,pre_pull]
  exact Crate.Pays.pull f h.special.healthy ha ht room


lemma Fiscal.low (h : p.Fiscal r) (ha : 0 ≤ a)
    (room : p.crate.Room (addC a t)) (deep : p.crate.Deep t)
    (e : p.Full a E) (f : p.Pays (addC a t) F) :
    p.money.pays (fun i => gap (F i) (p.push t E i)) 0 := by
  have le : (fun _ => t) ≤ addC a t := fun i => le_add_of_nonneg_left (ha i)
  refine tinyTriangle (h.spans (h.full_slice deep) (f.anti le)) (h.pull ha deep.1 room e f)
    (.of_forall fun i => ⟨gap_nonneg .., (gap_triangle _ (p.push t (p.pull t F) i) _).trans ?_⟩)
  apply add_le_add _ (Mor.gap_push ..)
  simp only [push, Register.pull, Mor.push_pull, TauDepth.tau_range, slice,
    gap, ← inf_assoc, inf_idem, le_rfl]

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian

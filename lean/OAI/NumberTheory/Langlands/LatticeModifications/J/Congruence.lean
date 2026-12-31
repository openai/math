module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.GaugeNear

/-! # Congruence subgroups of J -/

@[expose] public section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications.J

open Topology.Langlands
open AG _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) {E : Type} (σ : Equiv.Perm E)

def congruence (t : ℕ) : Subgroup (J p k n σ) where
  carrier := {x | x ∈ unit .. ∧ (gauge x).Near t}
  one_mem' := ⟨Subgroup.one_mem _, by simp [Gauge.Near]⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨Subgroup.mul_mem _ hx hy, ?_⟩
    have h := ((mem_unit.mp hx).1.mul ey)
    rw [neg_zero, zero_add, mul_sub, mul_one] at h
    unfold Gauge.Near
    rw [map_mul, map_mul]
    simpa using h.add ex
  inv_mem' := by
    rintro x ⟨hx,ex⟩
    refine ⟨Subgroup.inv_mem _ hx,?_⟩
    have h := (mem_unit.mp hx).2.mul ex
    rw [neg_zero, zero_add, mul_sub, mul_one, Gauge.matrix_inv_mul_matrix] at h
    rw [map_inv]
    exact h.symm

variable {p k n σ} {s t : ℕ} {x : J p k n σ}

lemma mem_congruence : x ∈ congruence p k n σ t ↔
    x ∈ unit .. ∧ (gauge x).Near t := Iff.rfl

lemma mem_congruence_of_pos (ht : 0 < t) :
    x ∈ congruence p k n σ t ↔ (gauge x).Near t :=
  ⟨fun h => h.2, fun h => ⟨mem_unit.mpr (h.bounded (by omega)),h⟩⟩

lemma congruence_le_unit : congruence p k n σ t ≤ unit .. := fun _ h => h.1

@[simp] lemma congruence_zero : congruence p k n σ 0 = unit .. := by
  refine congruence_le_unit.antisymm ?_
  intro x h
  refine ⟨h, ?_⟩
  have h' := (mem_unit.mp h).1
  rw [neg_zero] at h'
  simp only [Gauge.Near, Nat.cast_zero]
  exact h'.sub MatFamily.one_fil

lemma congruence_anti : Antitone (congruence p k n σ) :=
  fun _ _ le _ h => ⟨h.1,h.2.weaken (by omega)⟩

lemma mem_all_congruence (h : ∀ t, x ∈ congruence p k n σ t) : x = 1 := by
  apply J.ext; rw [map_one]
  apply Gauge.matrix_injective; rw [map_one]
  ext e i j
  refine Laurent.ext_digit fun z => ?_
  exact Laurent.fil_sub_iff.mp ((h (z.toNat+1)).2 e i j) z (by omega)

variable (p k n σ) [Finite E] [Valid p k n σ]

lemma isCO_congruence (t) : IsCO (congruence p k n σ t) := by
  have o : IsOpen (congruence p k n σ t : Set (J p k n σ)) := by
    change IsOpen ((unit p k n σ : Set (J p k n σ)) ∩ {x | (gauge x).Near t})
    refine Valid.co.isOpen.inter ?_
    unfold Gauge.Near MatFamily.Fil
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j => (Laurent.isOpen_fil _).preimage
        ((continuous_entry e i j).sub (continuous_const (y := (1 : MatFamily n E (Laurent p k)) e i j)))
  exact ⟨Valid.co.isCompact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o)
    congruence_le_unit,o⟩
lemma hasBasis_congruence : (𝓝 (1 : J p k n σ)).HasBasis (fun _ => True)
    (fun i => congruence p k n σ i) := by
  let c := congruence p k n σ
  constructor
  intro S
  constructor
  · intro h
    have hi : 1 ∈ interior S := mem_interior_iff_mem_nhds.mpr h
    by_contra! e
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun i => c i \ interior S)
      (fun i _ h => ⟨congruence_anti i.le_succ h.1,h.2⟩)
      (fun i => Set.sdiff_nonempty.mpr fun s => e i trivial (s.trans interior_subset))
      ((isCO_congruence ..).isCompact.diff isOpen_interior)
      (fun i => (isCO_congruence ..).isClosed.sdiff isOpen_interior)
    have hm := Set.mem_iInter.mp hx
    have : x = 1 := mem_all_congruence fun i => (hm i).1
    subst x
    exact (hm 0).2 hi
  · rintro ⟨i,-,s⟩
    exact mem_of_superset (isCO_congruence ..).mem_nhds s

end OAI.NumberTheory.Langlands.LatticeModifications.J

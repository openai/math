module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
import OAI.NumberTheory.Langlands.WittVector.Unit
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Matrix flecks and deformation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat Matrix Hasse

variable {p n : ℕ} [Fact p.Prime] {A B : Type}
  [CommRing A] [ZeroCast A p] [PerfectRing A p]
  [CommRing B] [ZeroCast B p] [PerfectRing B p]
  {L M : Lat p n A} {g h : MatUnit n (Ghost p A)}

def Soft (L : Lat p n A) (z : Matrix (Fin n) (Fin n) (Ghost p A)) : Prop :=
  ∀ v ∈ L.sub, z *ᵥ v - v ∈ (shrinkBy 1 L).sub

omit [PerfectRing A p] in
private lemma jac : (p : WittVector p A) ∈ Ideal.jacobson ⊥ := by
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  rw [WittVector.isUnit_iff_coeff_zero]
  change IsUnit (WittVector.constantCoeff ((p : WittVector p A) * y + 1))
  rw [map_add, map_mul, map_natCast, ZeroCast.eq_zero A p]; simp

namespace Soft

variable {z : Matrix (Fin n) (Fin n) (Ghost p A)}

lemma maps (s : Soft L z) {v} (hv : v ∈ L.sub) : z *ᵥ v ∈ L.sub := by
  have := L.sub.add_mem (shrinkBy_one_le L (s v hv)) hv
  rwa [sub_add_cancel] at this

lemma onto (s : Soft L z) {v} (hv : v ∈ L.sub) : ∃ u ∈ L.sub, z *ᵥ u = v := by
  let f : Vec p n A →ₗ[WittVector p A] Vec p n A :=
    { toFun := (z *ᵥ ·)
      map_add' := mulVec_add z
      map_smul' := fun _ _ => mulVec_smul .. }
  suffices L.sub ≤ L.sub.map f from this hv
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.iff_fg.mp L.rank.finite)
    le_rfl ?_
  intro v hv
  obtain ⟨y, hy, eq⟩ := (mem_transport ..).mp (s v hv)
  refine Submodule.mem_sup.mpr ⟨_, ⟨_, hv, rfl⟩, -(scale 1 y), ?_, ?_⟩
  · rw [scale_one]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul jac hy)
  · rw [eq]
    rw [← sub_eq_add_neg]
    exact sub_sub_cancel (z *ᵥ v) v

lemma unit (s : Soft L z) : IsUnit z := by
  apply mulVec_surjective_iff_isUnit.mp
  intro v
  induction v using L.isBC.inductionOn with
  | mem y =>
    obtain ⟨u, -, e⟩ := s.onto y.property
    exact ⟨u, e⟩
  | add v w hv hw =>
    obtain ⟨a, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := hw
    exact ⟨_, mulVec_add z a b⟩
  | smul a v hv =>
    obtain ⟨u, rfl⟩ := hv
    exact ⟨a • u, mulVec_smul ..⟩

end Soft

def Fleck (L : Lat p n A) (g : MatUnit n (Ghost p A)) : Prop := Soft L g.val

lemma Fleck.fix (s : Fleck L g) : Lat.gauge g L = L := by
  apply Lat.ext
  ext v : 1
  rw [Lat.gauge, mem_transport]
  exact ⟨by rintro ⟨_, hu, rfl⟩; exact Soft.maps s hu, Soft.onto s⟩

lemma Fleck.one (L : Lat p n A) : Fleck L 1 := by
  intro v _
  simp

lemma Fleck.mul (s : Fleck L g) (t : Fleck L h) : Fleck L (g*h) := by
  intro v hv
  have := Submodule.add_mem _ (s _ (Soft.maps t hv)) (t v hv)
  rwa [sub_add_sub_cancel, mulVec_mulVec] at this

lemma Fleck.conj (s : Fleck L g) (k) : Fleck (Lat.gauge k L) (k*g*k⁻¹) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := (mem_transport ..).mp hv
  change MatUnit.aut (k*g*k⁻¹) _ - _ ∈ _
  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
    LinearEquiv.mul_apply, ← _root_.map_sub, ← (Lat.shrinkHom_gauge k).shrink]
  exact (mem_transport ..).mpr ⟨_, s u hu, rfl⟩

lemma Fleck.map (s : Fleck L g) (f : A →+* B) :
    Fleck (L.map f) (MatUnit.map (Ghost.map f) g) := by
  rintro v hv
  suffices ∀ w : (L.map f).sub,
      (MatUnit.map (Ghost.map f) g).val *ᵥ w.val - w.val ∈ ((shrinkBy 1 L).map f).sub by
    rw [← Lat.map_shrink]; exact this ⟨_, hv⟩
  intro w
  induction w using (L.isBC_baseMap f).inductionOn with
  | mem u =>
    have e : (MatUnit.map (Ghost.map f) g).val *ᵥ (L.baseMap f u).val =
        Lat.mapVec f (g.val *ᵥ u.val) := MatUnit.aut_map ..
    rw [e, Lat.baseMap_apply, ← _root_.map_sub]
    exact ((shrinkBy 1 L).baseMap f ⟨_, s _ u.property⟩).property
  | add a b ha hb =>
    rw [Submodule.coe_add, mulVec_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c a ha =>
    rw [Submodule.coe_smul_of_tower, mulVec_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ ha

end OAI.NumberTheory.Langlands.LatticeModifications.Meed

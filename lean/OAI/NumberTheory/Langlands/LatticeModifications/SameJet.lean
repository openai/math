module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import Mathlib.Data.ENat.Basic

/-! # Congruence of lattice isomorphisms -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {l l' : ℕ∞}
  {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p]

namespace Lat

variable {L M : Lat p n R} {g g' g'' : MatUnit n (Ghost p R)}

/-- Gauges take the lattice to the same lattice and agree on it mod `p^l`. -/
structure SameJet (l : ℕ∞) (L : Lat p n R) (g g' : MatUnit n (Ghost p R)) : Prop where
  tgt : L.gauge g = L.gauge g'
  sub : ∀ (m : ℕ), m ≤ l → ∀ x ∈ L.sub,
    MatUnit.aut g x - MatUnit.aut g' x ∈ (shrinkBy m (L.gauge g)).sub

namespace SameJet

@[refl]
lemma refl (l : ℕ∞) (L : Lat p n R) (g) : L.SameJet l g g :=
  ⟨rfl, fun _ _ _ _ => by simp⟩

@[symm]
lemma symm (h : L.SameJet l g g') : L.SameJet l g' g :=
  ⟨h.tgt.symm, fun m hm x hx => by
    rw [← h.tgt, ← neg_sub]
    exact Submodule.neg_mem _ (h.sub _ hm x hx)⟩


lemma trans (h : L.SameJet l g g') (h' : L.SameJet l g' g'') : L.SameJet l g g'' :=
  ⟨h.tgt.trans h'.tgt, fun m hm x hx => by
    rw [← sub_add_sub_cancel _ (MatUnit.aut g' x)]
    refine Submodule.add_mem _ (h.sub _ hm x hx) ?_
    rw [h.tgt]
    exact h'.sub _ hm x hx⟩

lemma lower (h : L.SameJet l g g') (le : l' ≤ l) : L.SameJet l' g g' :=
  ⟨h.tgt, fun _ hm => h.sub _ (hm.trans le)⟩

lemma mul_left (h : L.SameJet l g g') (k) : L.SameJet l (k*g) (k*g') := by
  refine ⟨by rw [gauge_mul, gauge_mul, h.tgt], ?_⟩
  intro m hm x hx
  rw [gauge_mul, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← _root_.map_sub,
    gauge, ← transport_shrink]
  exact (mem_transport ..).mpr ⟨_, h.sub _ hm x hx,rfl⟩

lemma mul_right (h : (L.gauge g).SameJet l g' g'') : L.SameJet l (g'*g) (g''*g) := by
  refine ⟨by rw [gauge_mul, gauge_mul, h.tgt], ?_⟩
  intro m hm x hx
  rw [gauge_mul, map_mul, map_mul]
  exact h.sub _ hm (MatUnit.aut g x) ((mem_transport ..).mpr ⟨_,hx,rfl⟩)

lemma mul (h : L.SameJet l g g') {k k'} (hk : (L.gauge g).SameJet l k k') :
    L.SameJet l (k*g) (k'*g') :=
  hk.mul_right.trans (h.mul_left _)


lemma inv (h : L.SameJet l g g') : (L.gauge g).SameJet l g⁻¹ g'⁻¹ := by
  have h₂ : ((L.gauge g).gauge g⁻¹).SameJet l g' g := by
    rw [← gauge_mul, inv_mul_cancel, gauge_one]
    exact h.symm
  simpa using h₂.mul_right.mul_left g'⁻¹

lemma map (h : L.SameJet l g g') (f : R →+* S) :
    (L.map f).SameJet l (MatUnit.map (Ghost.map f) g) (MatUnit.map (Ghost.map f) g') := by
  refine ⟨by rw [← map_gauge, ← map_gauge, h.tgt], ?_⟩
  intro m hm
  rw [← map_gauge, ← map_shrink]
  let d := ((MatUnit.aut (MatUnit.map (Ghost.map f) g)).toLinearMap -
    (MatUnit.aut (MatUnit.map (Ghost.map f) g')).toLinearMap).restrictScalars (WittVector p S)
  change spanMap (mapVec f) L.sub ≤ Submodule.comap d ((shrinkBy m (L.gauge g)).map f).sub
  rw [spanMap_le]
  intro x hx
  have e : d (mapVec f x) = mapVec f (MatUnit.aut g x - MatUnit.aut g' x) := by
    rw [_root_.map_sub]
    exact congrArg₂ (· - ·) (MatUnit.aut_map (Ghost.map f) g x) (MatUnit.aut_map (Ghost.map f) g' x)
  rw [Submodule.mem_comap, Submodule.mem_comap, e]
  exact ((shrinkBy m (L.gauge g)).baseMap f ⟨_,h.sub _ hm x hx⟩).property


private lemma nearby_sub (h : L.SameJet l g g') {a} (w : Within a L M)
    (m : ℕ) (le : (m : ℕ∞) + a + a ≤ l) (x) (hx : x ∈ M.sub) :
    MatUnit.aut g x - MatUnit.aut g' x ∈ (shrinkBy m (M.gauge g)).sub := by
  have hx' := (shrink_le ..).mp w.backward _ hx
  have hx'' := h.sub (m+a+a) (by simpa) _ hx'
  rw [scale_apply, map_smul, map_smul, ← smul_sub, ← scale_apply,
    show ((m+a+a : ℕ) : ℤ) = a + (m+a) by omega, shrinkBy_add] at hx''
  have hy := (mem_transport_iff ..).mp hx''
  rw [LinearEquiv.symm_apply_apply, shrinkBy_add, gauge, ← transport_shrink] at hy
  exact shrinkBy_mono _ (transport_mono _ w.forward) hy

private lemma nearby_le (h : L.SameJet l g g') {a} (w : Within a L M)
    (le : (a : ℕ∞) + a ≤ l) : M.gauge g' ≤ M.gauge g := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (mem_transport ..).mp hy
  have h' := h.nearby_sub w 0 (by simpa) _ hx
  rw [Nat.cast_zero, shrinkBy_zero] at h'
  exact (sub_sub_cancel (MatUnit.aut g x) _ : _ = MatUnit.aut g' x) ▸
    (M.gauge g).sub.sub_mem ((mem_transport ..).mpr ⟨x,hx,rfl⟩) h'


/-- Changing lattice costs twice the distance bound. -/
lemma nearby (h : L.SameJet l g g') {a} (w : Within a L M)
    (le : l' + a + a ≤ l) : M.SameJet l' g g' := by
  have le' : (a : ℕ∞) + a ≤ l :=
    (add_le_add_left (le_add_self) _).trans le
  exact ⟨le_antisymm (h.symm.nearby_le w le') (h.nearby_le w le'),
    fun m hm => h.nearby_sub w m ((add_le_add_left (add_le_add_left hm _) _).trans le)⟩

end SameJet
end Lat

namespace Lats

variable {L M : Lats p n E R} {g g' g'' : Gauge n E (Ghost p R)}

/-- Gauge families agree on the lattices to precision l. -/
@[expose] def SameJet (l : ℕ∞) (L : Lats p n E R) (g g' : Gauge n E (Ghost p R)) : Prop :=
  ∀ i, (L i).SameJet l (g i) (g' i)

namespace SameJet

@[refl] lemma refl (l : ℕ∞) (L : Lats p n E R) (g) : L.SameJet l g g :=
  fun _ => .refl ..

@[symm] lemma symm (h : L.SameJet l g g') : L.SameJet l g' g :=
  fun i => (h i).symm

lemma trans (h : L.SameJet l g g') (h' : L.SameJet l g' g'') : L.SameJet l g g'' :=
  fun i => (h i).trans (h' i)

lemma lower (h : L.SameJet l g g') (le : l' ≤ l) : L.SameJet l' g g' :=
  fun i => (h i).lower le


lemma tgt (h : L.SameJet l g g') : L.gauge g = L.gauge g' :=
  funext fun i => (h i).tgt

lemma mul (h : L.SameJet l g g') {k k'} (hk : (L.gauge g).SameJet l k k') :
    L.SameJet l (k*g) (k'*g') :=
  fun i => (h i).mul (hk i)

lemma inv (h : L.SameJet l g g') : (L.gauge g).SameJet l g⁻¹ g'⁻¹ :=
  fun i => (h i).inv

lemma map (h : L.SameJet l g g') (f : R →+* S) :
    (L.map f).SameJet l (Gauge.map (Ghost.map f) g) (Gauge.map (Ghost.map f) g') :=
  fun i => (h i).map f

lemma nearby (h : L.SameJet l g g') {a} (w : Within a L M)
    (le : l' + a + a ≤ l) : M.SameJet l' g g' :=
  fun i => (h i).nearby (w.apply i) le

end SameJet
end Lats
end OAI.NumberTheory.Langlands.LatticeModifications


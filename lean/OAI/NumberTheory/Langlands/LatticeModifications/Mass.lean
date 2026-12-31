module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
public import OAI.NumberTheory.Langlands.Ghost
public import OAI.NumberTheory.Langlands.Witt.Laurent.Order

import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-!
# Lattice mass over a perfect field

The negative valuation of a frame determinant. Larger lattice larger
mass. Used as a strictly increasing modular rank function.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG Matrix

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K]

namespace Ghost

variable (p K) in
/-- Ghosts over a field are just Laurents. -/
def fieldEquiv : Ghost p K ≃+* Laurent p K :=
  (RingEquiv.ofBijective _ (field_bijective K)).symm

@[simp] lemma fieldEquiv_symm (x : Laurent p K) :
    (fieldEquiv p K).symm x = algebraMap _ _ x := rfl

@[simp] lemma fieldEquiv_rat (x : Laurent p K) :
    fieldEquiv p K (algebraMap _ _ x) = x :=
  (fieldEquiv p K).apply_symm_apply _

@[simp] lemma fieldEquiv_witt (x : WittVector p K) :
    fieldEquiv p K (algebraMap _ _ x) = Laurent.of x := by
  rw [IsScalarTower.algebraMap_apply _ (Laurent p K),fieldEquiv_rat]

lemma fieldEquiv_map {K' : Type} [Field K'] (φ : K →+* K') (x : Ghost p K) :
    fieldEquiv p K' (map φ x) = Laurent.map φ (fieldEquiv p K x) := by
  obtain ⟨x,rfl⟩ := (field_bijective K).surjective x
  simp

end Ghost

variable [ZeroCast K p] [PerfectRing K p]

namespace Lat

local notation "W" => WittVector p K
local notation "G" => Ghost p K

def detOrd (g : MatUnit n G) : WithTop ℤ :=
  (Ghost.fieldEquiv p K g.val.det).ord

lemma detOrd_int (g : MatUnit n G) : ∃ i : ℤ, detOrd g = i :=
  Laurent.exists_ord_eq
    (((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).map (Ghost.fieldEquiv p K)).ne_zero

lemma detOrd_mul (g h : MatUnit n G) : detOrd (g*h) = detOrd g + detOrd h := by
  rw [detOrd,detOrd,detOrd,Units.val_mul,det_mul,map_mul,Laurent.ord_mul]

lemma detOrd_anti {g h : MatUnit n G} (he : ofFrame g ≤ ofFrame h) :
    detOrd h ≤ detOrd g := by
  obtain ⟨D,e⟩ := Columns.span_le_iff (A := W) (g := h) (g' := g) |>.mp he
  rw [detOrd,detOrd, ← e,det_mul,map_mul,Laurent.ord_mul,
    ← RingHom.map_det, Ghost.fieldEquiv_witt]
  exact le_add_of_nonneg_right (Laurent.le_ord_iff.mpr (Laurent.fil_of _))

/-- Lattice mass. -/
def mass (L : Lat p n K) : ℤ :=
  - (detOrd_int (ofFrame_surjective L).choose).choose

lemma mass_ofFrame (g : MatUnit n G) :
    detOrd g = ↑(-(ofFrame g).mass) := by
  let h := ofFrame_surjective (ofFrame g)
  rw [mass,neg_neg, ← (detOrd_int _).choose_spec]
  exact le_antisymm (detOrd_anti h.choose_spec.le) (detOrd_anti h.choose_spec.ge)

lemma mass_mono : Monotone (mass : Lat p n K → ℤ) := by
  intro L M h
  obtain ⟨g,rfl⟩ := ofFrame_surjective L
  obtain ⟨a,rfl⟩ := ofFrame_surjective M
  have := detOrd_anti h
  rwa [mass_ofFrame,mass_ofFrame,WithTop.coe_le_coe,neg_le_neg_iff] at this

@[simp] lemma mass_std : mass (std p n K) = 0 := by
  have h := mass_ofFrame (1 : MatUnit n G)
  rw [ofFrame_one,detOrd,Units.val_one,det_one,map_one,Laurent.ord_one] at h
  exact neg_eq_zero.mp (WithTop.coe_eq_coe.mp h.symm)

lemma mass_mul (g h : MatUnit n G) :
    mass (ofFrame (g*h)) = (ofFrame g).mass + (ofFrame h).mass := by
  have := detOrd_mul g h
  rwa [mass_ofFrame,mass_ofFrame,mass_ofFrame, ← WithTop.coe_add, WithTop.coe_eq_coe,
    ← neg_add,neg_inj] at this

lemma mass_gauge (g : MatUnit n G) (L : Lat p n K) :
    mass (L.gauge g) = (ofFrame g).mass + L.mass := by
  obtain ⟨h,rfl⟩ := ofFrame_surjective L
  rw [← ofFrame_mul, mass_mul]

@[simp]
lemma mass_map {K' : Type} [Field K'] [ZeroCast K' p] [PerfectRing K' p]
    (φ : K →+* K') (L : Lat p n K) : mass (L.map φ) = L.mass := by
  obtain ⟨g,rfl⟩ := ofFrame_surjective L
  rw [map_ofFrame, ← neg_inj, ← WithTop.coe_eq_coe, ← mass_ofFrame, ← mass_ofFrame]
  change Laurent.ord (Ghost.fieldEquiv p _ (((Ghost.map φ).mapMatrix _).det)) = _
  rw [← RingHom.map_det,Ghost.fieldEquiv_map,Laurent.ord_map φ.injective]
  rfl

lemma mass_rat (g : MatUnit n (Laurent p K)) :
    g.val.det.ord = ↑(-(ofFrame (MatUnit.map (algebraMap _ G) g)).mass) := by
  rw [← mass_ofFrame,detOrd]
  change _ = Laurent.ord (Ghost.fieldEquiv p _ (((algebraMap _ G).mapMatrix _).det))
  rw [← RingHom.map_det,Ghost.fieldEquiv_rat]

omit [ZeroCast K p] [PerfectRing K p] in
lemma Down.rank_le {L M : Lat p n K} {r} (h : Down r L M) : r ≤ n := by
  have := L.rank_red.finite
  rw [← L.rank_red.finrank, ← h.hasRank.finrank]
  exact Submodule.finrank_quotient_le _

lemma Down.mass {L M : Lat p n K} {r} (h : Down r L M) :
    L.mass - M.mass = r := by
  obtain ⟨S,-,hs⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ (α := Fin n)).card from by simpa using h.rank_le)
  let D : Matrix (Fin n) (Fin n) G := diagonal (fun i => if i ∈ S then p else 1)
  have he : D.det = (p:G) ^ r := by
    rw [det_diagonal, ← Finset.prod_filter]
    simp [hs]
  have hu : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr (he.symm ▸ (isUnit_p ..).pow _)
  have hd : hu.unit.val = diagonal
      (fun i => if i ∈ S then algebraMap W G p else 1) := by
    rw [map_natCast]; rfl
  have := WittVector.isLocalRing p K
  obtain ⟨g,hL,hM⟩ := (Columns.modification_iff (Ghost.witt_injective p K) (leg_p ..)
    (M := M.sub) L.isBC (by simpa using L.rank) (· ∈ S) hu.unit hd).mp (by simpa [hs])

  rw [show L = ofFrame g from sub_injective hL.symm,
    show M = ofFrame (g*hu.unit) from sub_injective hM.symm, mass_mul,
    ← sub_sub, sub_self,zero_sub]
  have ordpow (k : ℕ) : Laurent.ord ((p:Laurent p K)^k) = ↑(k:ℤ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Laurent.ord_mul,ih]; simp
  rw [← WithTop.coe_eq_coe, ← mass_ofFrame,detOrd,hu.unit_spec,he,map_pow,map_natCast,ordpow]

lemma mass_shrink (L : Lat p n K) (i : ℤ) :
    (shrinkBy i L).mass = L.mass - i * n := by
  have step (j : ℤ) :
      (shrinkBy j L).mass - (shrinkBy (1+j) L).mass = n := by
    rw [shrinkBy_add]
    exact Down.mass (down_full.mpr rfl)
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e := step i
    rw [add_mul,one_mul,add_comm (i:ℤ) 1]
    omega
  | pred i ih =>
    have e := step (-(i:ℤ)-1)
    rw [add_sub_cancel] at e
    rw [sub_mul,one_mul]
    omega

end Lat
end OAI.NumberTheory.Langlands.LatticeModifications

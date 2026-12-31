module

public import OAI.NumberTheory.Langlands.LatticeModifications.DropAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Membership
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field

/-!
# Witt frames, lattice bounds and determinant digits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open Langlands

open Langlands.AG Function

open Langlands.Witt Matrix Witness

abbrev Mat (p n : ℕ) (A : Type) [CommRing A] := Matrix (Fin n) (Fin n) (WittVector p A)

variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}

section
variable {A : Type} [CommRing A]
variable {B : Type} [CommRing B]

def mm (f : A →+* B) (M : Mat p n A) : Mat p n B := M.map (WittVector.map f)

lemma det_mm (f : A →+* B) (M : Mat p n A) :
    (mm f M).det = WittVector.map f M.det := (RingHom.map_det ..).symm

lemma col_mm (f : A →+* B) (M : Mat p n A) (i) :
    (mm f M).col i = Witness.map f (M.col i) := rfl

lemma coeff_mm (f : A →+* B) (M : Mat p n A) (i) :
    (mm f M).det.coeff i = f (M.det.coeff i) := by rw [det_mm]; rfl

lemma mm_comp {C : Type} [CommRing C] (f : A →+* B) (g : B →+* C) (M : Mat p n A) :
    mm (g.comp f) M = mm g (mm f M) := rfl

end

variable {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
variable {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p]
variable {M : Mat p n A} {L : Lat p n A}

def Shows (M : Mat p n A) (L : Lat p n A) : Prop :=
  ∃ g : MatUnit n (Ghost p A), g.val = M.map (algebraMap _ _) ∧ Lat.ofFrame g = L

lemma Shows.map (h : Shows M L) (f : A →+* B) : Shows (mm f M) (L.map f) := by
  obtain ⟨g,e,rfl⟩ := h
  rw [Lat.map_ofFrame]
  refine ⟨_,?_,rfl⟩
  change g.val.map (Ghost.map f) = _
  rw [e]
  ext i j : 1; exact Ghost.map_witt f (M i j)

lemma Shows.le (h : Shows M L) (N : Lat p n A) :
    L ≤ N ↔ ∀ i, In N (M.col i) := by
  obtain ⟨g,e,rfl⟩ := h
  change Columns.span _ g ≤ _ ↔ _
  rw [Columns.span_eq,Submodule.span_le,e,Set.range_subset_iff]
  rfl

lemma Shows.cols (h : Shows M L) : ∀ i, In L (M.col i) := (h.le _).mp le_rfl

lemma Shows.below (h : Shows M L) : L ≤ Lat.std .. :=
  (h.le _).mpr fun _ => Lat.mem_std.mpr fun _ => ⟨_,rfl⟩

lemma Shows.unique (h : Shows M L) {N} (h' : Shows M N) : L = N :=
  le_antisymm ((h.le _).mpr h'.cols) ((h'.le _).mpr h.cols)

lemma Shows.mem (h : Shows M L) (v) : In L v ↔ ∃ w, M *ᵥ w = v := by
  obtain ⟨g,e,rfl⟩ := h
  change (∃ w, Columns.build _ g w = algebraMap _ _ ∘ v) ↔ _
  refine exists_congr fun w => ?_
  let φ := algebraMap (WittVector p A) (Ghost p A)
  have eq : Columns.build _ g w = φ ∘ (M *ᵥ w) := by
    rw [Columns.build_apply,e]; exact funext fun i => (φ.map_mulVec M w i).symm
  rw [eq]
  exact ((Ghost.witt_injective ..).comp_left).eq_iff

lemma Shows.above (h : Shows M L) (hd : M.det ∣ (p : WittVector p A)^d) :
    shrinkBy (d:ℤ) (Lat.std ..) ≤ L := by
  apply (Lat.shrink_le ..).mpr
  intro x hx
  obtain ⟨u,e⟩ := hd
  rw [Lat.scale_nat,e, mul_comm, mul_smul]
  apply Submodule.smul_mem
  obtain ⟨v,hv⟩ := (Lat.stdEquiv ..).surjective ⟨x,hx⟩
  have vx : algebraMap _ _ ∘ v = x := congrArg Subtype.val hv
  have hm : In L (M.det • v) :=
    (h.mem _).mpr ⟨M.adjugate *ᵥ v, by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩
  rw [In, show algebraMap _ _ ∘ (M.det • v) = M.det • x from by
    rw [← vx]; ext i : 1; exact (map_mul ..).trans (Algebra.smul_def ..).symm] at hm
  exact hm

lemma shows_exists' (M : Mat p n A)
    (u : IsUnit ((algebraMap _ (Ghost p A)) M.det)) : ∃ L, Shows M L := by
  let f := algebraMap (WittVector p A) (Ghost p A)
  have h : IsUnit (f.mapMatrix M) := by rwa [isUnit_iff_isUnit_det, ← f.map_det]
  exact ⟨_,h.unit,rfl,rfl⟩

lemma shows_exists (hd : M.det ∣ (p : WittVector p A)^d) : ∃ L, Shows M L := by
  apply shows_exists'
  refine isUnit_of_dvd_unit (map_dvd _ hd) ?_
  rw [map_pow,map_natCast,← Lat.power_one]
  exact (Units.isUnit _).pow _

variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]

section
variable {M : Mat p n K} {L : Lat p n K}

lemma exists_shows (h : L ≤ Lat.std ..) : ∃ M, Shows M L := by
  obtain ⟨g,rfl⟩ := Lat.ofFrame_surjective L
  choose w hw using fun j => Lat.mem_std.mp
    (show g.val.col j ∈ (Lat.std p n K).sub from h (Columns.col_mem _ _ _))
  refine ⟨Matrix.of (fun i j => w j i), g, ?_, rfl⟩
  ext i j : 1
  exact (hw j i).symm

lemma Shows.mass (h : Shows M L) :
    (Laurent.of M.det).ord = ↑(-L.mass) := by
  obtain ⟨g,e,rfl⟩ := h
  have t : g.val.det = algebraMap _ _ M.det := by rw [e]; exact (RingHom.map_det ..).symm
  have eq := Lat.mass_ofFrame g
  rwa [Lat.detOrd,t,Ghost.fieldEquiv_witt] at eq

lemma digit_zero (a : WittVector p K) (d : ℕ) :
    (Laurent.of a).digit d = 0 ↔ a.coeff d = 0 := by
  rw [Laurent.digit_of_nat, ← WittVector.digit_pow, pow_eq_zero_iff]
  exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero

lemma Shows.coeff (h : Shows M L) (m : L.mass = -(d:ℤ)) :
    (∀ i < d, M.det.coeff i = 0) ∧ M.det.coeff d ≠ 0 := by
  have e := h.mass
  rw [m,neg_neg,Laurent.ord_eq_iff] at e
  exact ⟨fun i hi => (digit_zero ..).mp (e.1 _ (by omega)),(digit_zero ..).not.mp e.2⟩

lemma shows_of_coeff (ne : M.det.coeff d ≠ 0) (m : L.mass = -(d:ℤ))
    (cols : ∀ i, In L (M.col i)) : Shows M L := by
  have hz : Laurent.of M.det ≠ 0 := by
    intro h
    have := Laurent.of_injective (h.trans (map_zero _).symm)
    simp [this] at ne
  have u := (isUnit_iff_ne_zero.mpr hz).map (Ghost.fieldEquiv p K).symm
  rw [← Ghost.fieldEquiv_witt, RingEquiv.symm_apply_apply] at u
  obtain ⟨N,hN⟩ := shows_exists' M u
  suffices N = L by rwa [← this]
  refine Lat.eq_of_le_mass ((hN.le _).mpr cols) ?_
  by_contra! h
  apply ne
  have fi := Laurent.le_ord_iff.mp hN.mass.ge
  exact (digit_zero ..).mp (fi _ (by omega))

end

lemma associated_of_coeff (x : WittVector p A)
    (z : ∀ i < d, x.coeff i = 0) (u : IsUnit (x.coeff d)) :
    Associated x ((p : WittVector p A)^d) := by
  obtain ⟨w,rfl⟩ := (pow_dvd ..).mpr z
  have e := w.digit_mul_pow_add 0 d
  simp only [Nat.zero_add,WittVector.digit_zero_eq] at e
  rw [mul_comm, ← WittVector.digit_pow, e] at u
  have uw : IsUnit w := (WittVector.isUnit_iff_coeff_zero w).mpr
    (isUnit_of_dvd_unit (dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) u)
  exact Associated.symm ⟨uw.unit,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

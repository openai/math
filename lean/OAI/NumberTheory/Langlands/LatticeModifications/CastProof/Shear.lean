module

public import OAI.NumberTheory.Langlands.Diagonals
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge

/-!
# Straightening a step via triangular Witt shears
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open Lat AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def pos (v : Vec p n R) (i : Fin n) : Vec p 1 R := fun _ => v i

variable {L : Fin n → Lat p 1 R}

/-- Reduction modulo p at coordinate i. -/
def crumb (v : (diag L).sub) (i) : (L i).Red :=
  (L i).red (diagEquiv L v i)

/-- A step from a diagonal lattice described by pivots t and triangular
coefficients. M is the new lattice shrunk to make a down modification. -/
structure Bent (L : Fin n → Lat p 1 R) (t : Finset (Fin n)) (d : Fin n → ℤ)
    (M : Lat p n R) where
  le : M ≤ diag L
  f (i : t) (j : Fin n) : (L j).Red →ₗ[R] (L i).Red
  nz (i j) : f i j ≠ 0 → j ∉ t ∧ d i ≤ d j
  mem (v : (diag L).sub) : v.val ∈ M.sub ↔
    ∀ i : t, crumb v i + ∑ j, f i j (crumb v j) = 0

namespace Bent

abbrev End1 (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :=
  Module.End (Ghost p R) (Vec p 1 R)

lemma lift {A B : Lat p 1 R} (f : A.Red →ₗ[R] B.Red) :
    ∃ u : End1 p R, (f = 0 → u = 0) ∧ ∀ x : A.sub, ∃ y : B.sub,
      u x = y ∧ B.red y = f (A.red x) := by
  by_cases h : f = 0
  · subst f; exact ⟨0, fun _ => rfl, fun _ => ⟨0, rfl, map_zero _⟩⟩
  let := Module.compHom B.Red (WittVector.constantCoeff (p := p) (R := R))
  let g : B.sub →ₗ[WittVector p R] B.Red := { B.red with map_smul' := B.red.map_smul' }
  let t : A.sub →ₗ[WittVector p R] B.Red :=
    { f.comp A.red with map_smul' := (f.comp A.red).map_smul' }
  have := A.rank.projective
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g t B.surjective_red
  obtain ⟨u, hu, -⟩ := A.isBC ((inc B.sub).comp l)
  exact ⟨u, fun e => (h e).elim, fun x => ⟨l x, hu x, LinearMap.congr_fun hl x⟩⟩

variable {t : Finset (Fin n)} {d : Fin n → ℤ} {M : Lat p n R}
  (b : Bent L t d M)

def u (i : t) (j : Fin n) : End1 p R := (lift (b.f i j)).choose

lemma u_ne (i j) (h : b.u i j ≠ 0) : j ∉ t ∧ d i ≤ d j :=
  b.nz _ _ (fun e => h ((lift _).choose_spec.1 e))

lemma u_red (i : t) (j) (x : (L j).sub) : ∃ y : (L i).sub,
    b.u i j x = y ∧ (L i).red y = b.f i j ((L j).red x) :=
  (lift _).choose_spec.2 x

lemma u_mem (i : t) (j) {x} (hx : x ∈ (L j).sub) :
    b.u i j x ∈ (L i).sub :=
  (b.u_red i j ⟨x, hx⟩).elim fun y e => e.1.symm ▸ y.property

def tilt : Module.End (Ghost p R) (Vec p n R) where
  toFun v i := if h : i ∈ t then (∑ j, b.u ⟨i, h⟩ j (pos v j)) 0 else 0
  map_add' v w := by
    have this j : pos (v + w) j = pos v j + pos w j := rfl
    funext i; by_cases h : i ∈ t <;> simp [h, this, Finset.sum_add_distrib]
  map_smul' a v := by
    have this j : pos (a • v) j = a • pos v j := rfl
    funext i; by_cases h : i ∈ t <;> simp [h, this, Finset.mul_sum]

lemma tilt_on (v) (i : t) :
    pos (b.tilt v) i = ∑ j, b.u i j (pos v j) := by
  funext k; obtain rfl := Subsingleton.elim 0 k; exact dite_eq_left i.property

lemma tilt_off (v) (i) (h : i ∉ t) : pos (b.tilt v) i = 0 := by
  funext k; exact dite_eq_right h

lemma tilt_tilt (v) : b.tilt (b.tilt v) = 0 := by
  funext i
  suffices pos (b.tilt (b.tilt v)) i = 0 from congrFun this 0
  by_cases h : i ∈ t
  · refine (b.tilt_on _ ⟨i, h⟩).trans (Finset.sum_eq_zero fun j _ => ?_)
    by_cases e : b.u ⟨i, h⟩ j = 0
    · rw [e]; rfl
    · rw [b.tilt_off v j (b.u_ne _ _ e).1, map_zero]
  · exact b.tilt_off _ i h

lemma tilt_mem (A : Fin n → Lat p 1 R)
    (h : ∀ (i : t) (j), ∀ x ∈ (A j).sub, b.u i j x ∈ (A i).sub) (v) (hv : v ∈ (diag A).sub) :
    b.tilt v ∈ (diag A).sub := by
  intro i
  change pos _ i ∈ _
  by_cases hi : i ∈ t
  · exact (b.tilt_on v ⟨i, hi⟩).symm ▸ (A i).sub.sum_mem (fun j _ => h ⟨i, hi⟩ j _ (hv j))
  · rw [b.tilt_off v i hi]; exact Submodule.zero_mem _

def shear : Aut p n R where
  __ := LinearMap.id + b.tilt
  invFun w := w - b.tilt w
  left_inv w := by
    change w + _ - b.tilt (w + _) = w
    rw [map_add, tilt_tilt, add_zero, add_sub_cancel_right]
  right_inv w := by
    change w - _ + b.tilt (w - _) = w
    rw [_root_.map_sub, tilt_tilt, sub_zero, sub_add_cancel]

lemma shear_red (v : (diag L).sub) (w : (diag L).sub) (e : w.val = b.shear v) (i : t) :
    crumb w i = crumb v i + ∑ j, b.f i j (crumb v j) := by
  choose y hy ry using fun j => b.u_red i j (diagEquiv L v j)
  have h : diagEquiv L w i = diagEquiv L v i + ∑ j, y j := by
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_sum]
    simp_rw [← hy]
    change pos w.val i = _
    rw [e]
    exact congrArg (pos v.val i + ·) (b.tilt_on v i)
  unfold crumb
  rw [h, map_add, map_sum]
  simp_rw [ry]

variable [ZeroCast R p] [PerfectRing R p]

lemma fixes (A : Fin n → Lat p 1 R)
    (h : ∀ (i : t) (j), ∀ x ∈ (A j).sub, b.u i j x ∈ (A i).sub) :
    transport b.shear (diag A) = diag A := by
  apply Lat.ext
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_transport ..).mp hx
    exact Submodule.add_mem _ hy (b.tilt_mem A h y hy)
  · intro x hx
    exact (mem_transport_iff ..).mpr (Submodule.sub_mem _ hx (b.tilt_mem A h x hx))

lemma fixes_high : transport b.shear (diag L) = diag L :=
  b.fixes L (fun i j _ => b.u_mem i j)

lemma fixes_depth :
    transport b.shear (diag (fun j => shrinkBy (d j) (L j))) =
      diag (fun j => shrinkBy (d j) (L j)) := by
  apply b.fixes
  intro i j x hx
  by_cases e : b.u i j = 0
  · rw [e]; exact Submodule.zero_mem _
  obtain ⟨y, hy, rfl⟩ := (mem_transport (scale (d j)) _ _).mp hx
  apply shrinkBy_anti (L i) (b.u_ne i j e).2
  exact (mem_transport (scale (d j)) _ _).mpr ⟨_, b.u_mem _ _ hy, by rw [scale_apply, scale_apply, map_smul]⟩

lemma straight {r} (e : t.card = r) :
    transport b.shear M = (diag L).modify (redPoint L t e) := by
  let N := (diag L).modify (redPoint L t e)
  have h (w : (diag L).sub) :
      w.val ∈ (transport b.shear M).sub ↔ w.val ∈ N.sub := by
    have hy : b.shear.symm w ∈ (diag L).sub :=
      (mem_transport_iff ..).mp (b.fixes_high.symm ▸ w.property)
    let v : (diag L).sub := ⟨_, hy⟩
    refine (mem_transport_iff ..).trans ((b.mem v).trans (Iff.trans ?_ (Lat.mem_modify _ _).symm))
    change _ ↔ (fun i : t => redDiag L ((diag L).red w) i) = 0
    rw [redDiag_apply, funext_iff]
    exact forall_congr' fun i => iff_of_eq (congrArg (· = 0) (b.shear_red v w
      (b.shear.apply_symm_apply _).symm i).symm)
  have le : transport b.shear M ≤ diag L := (transport_mono _ b.le).trans b.fixes_high.le
  exact le_antisymm (fun x hx => (h ⟨x, le hx⟩).mp hx)
    (fun x hx => (h ⟨x, (down_modify _).le hx⟩).mpr hx)

end Bent
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof

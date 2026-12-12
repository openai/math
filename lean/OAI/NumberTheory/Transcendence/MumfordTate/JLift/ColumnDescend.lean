module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryDefs
import OAI.NumberTheory.Transcendence.Groups.Structure.JointDiagonal
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryFiniteness
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualRational
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# Descending functions through a central isogeny
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups
open Matrix hiding mul_inv_rev

local notation "gm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

/-- Tested entries in each column and dual row: powers and products. -/
abbrev DualTests (m : Type) := m × ((Bool × m) ⊕ (m × m))

section
variable {R S : Type} [CommRing R] [CommRing S]

def dualTest (d : ℕ) (y : GL n R) : DualTests n → R
  | (j, .inl (false,i)) => y.val i j ^ d
  | (j, .inl (true,i)) => (y⁻¹).val j i ^ d
  | (j, .inr (i,k)) => y.val i j * (y⁻¹).val j k

lemma dualTest_map (f : R →+* S) (d : ℕ) (y : GL n R) (i) :
    f (dualTest d y i) = dualTest d (gm f y) i := by
  rcases i with ⟨_, ⟨_ | _, _⟩ | ⟨_,_⟩⟩
  · exact map_pow ..
  · exact map_pow ..
  · exact map_mul ..

end

structure DualBasis (c : Cover G) where
  d : ℕ
  pos : 0 < d
  basis : GL (Fin c.m) qbar
  poly : DualTests (Fin c.m) → MvPolynomial (Bool × n × n) qbar
  descends {y} : y ∈ c.H.pts ℂ → ∀ i,
    MvPolynomial.aeval (glEntries (c.q y)) (poly i) =
      dualTest d (y * gm (algebraMap qbar ℂ) basis) i

lemma dualTest_mul (d : ℕ) (y z : GL n ℂ) (hz : z ^ d = 1)
    {s} (hs : z.val = diagonal s) : dualTest d (y*z) = dualTest d y := by
  have hd (j) : (s j) ^ d = 1 := by
    replace hz := congrArg Units.val hz
    rw [Units.val_pow_eq_pow_val, hs, diagonal_pow] at hz
    simpa using congrArg (· j j) hz
  have e : (y⁻¹).val = diagonal s * ((y*z)⁻¹).val := by
    rw [← hs, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
  funext ⟨j, t⟩
  rcases t with ⟨_ | _, i⟩ | ⟨i,k⟩
  · rw [dualTest, dualTest, Units.val_mul, hs, mul_diagonal, mul_pow, hd, mul_one]
  · rw [dualTest, dualTest, e, diagonal_mul, mul_pow, hd, one_mul]
  · rw [dualTest, dualTest, e, Units.val_mul, hs, mul_diagonal, diagonal_mul, mul_assoc]

local notation "emb" => (algebraMap qbar ℂ)

lemma dualTest_equivariant (d : ℕ) (B : GL n qbar) (i) :
    EquivariantOver qbar (fun y : GL n ℂ => dualTest d (y * gm emb B) i) := by
  intro σ hσ y
  change σ.toRingHom _ = _
  rw [dualTest_map, map_mul, twist_gl_eq_map]
  have h : gm σ.toRingHom (gm emb B) = gm emb B :=
    Units.ext <| Matrix.ext fun _ _ => hσ _
  rw [h]

lemma dualTest_regular (d : ℕ) (i) : Regular (fun y : GL n ℂ => dualTest d y i) := by
  rcases i with ⟨_, ⟨_ | _, _⟩ | _⟩ <;> simp only [dualTest] <;> fun_prop

lemma descends (h : c.Isogeny ℂ) (f : GL (Fin c.m) ℂ → ℂ) (hr : Regular f)
    (he : EquivariantOver qbar f) (hi : ∀ y z, z ∈ c.Z ℂ → f (y*z) = f y) :
    ∃ p : MvPolynomial (Bool × n × n) qbar,
      ∀ y ∈ c.H.pts ℂ, MvPolynomial.aeval (glEntries (c.q y)) p = f y := by
  choose y hy using (fun x : G.group ℂ =>
    show (c.fiber x.val).Nonempty from h.surj (h.target.mem.mp x.prop))
  let F x := f (y x)
  have eq (x : G.group ℂ) {z} (hz : z ∈ c.fiber x.val) : F x = f z := by
    simpa using hi z _ (h.inv_mul_Z hz (hy x))
  have reg : Regular F := by
    have : Affine (G.group ℂ) := h.target.closed.affine
    have : Affine (c.H.group ℂ) := h.source.closed.affine
    apply Regular.of_comp_surjective _ h.regular h.surjective
    exact (hr.comp regular_subtype_val).congr fun z =>
      (eq (h.hom z) ⟨h.source.mem.mp z.prop, rfl⟩).symm
  have rat : RationalOn qbar (s := (G.group ℂ : Set (GL n ℂ))) F := by
    intro σ e x hx hx'
    have hm := (h.twist_fiber σ x).mapsTo (hy ⟨x,hx⟩)
    exact (he σ e _).trans (eq ⟨_,hx'⟩ hm).symm
  obtain ⟨p,hp⟩ := ((zInducing_glEntries.restrict _).regular_rationalOn_iff
      (equivariantOver_glEntries.restrict _) (h.target.definedOver.of_rat qbar)).mp ⟨reg, rat⟩
  exact ⟨p, fun z hz => (hp (h.hom ⟨z,h.source.mem.mpr hz⟩)).trans (eq _ ⟨hz,rfl⟩)⟩

theorem exists_dual (hc : c.GenericGood) : Nonempty (DualBasis c) := by
  let d := (c.Z qbar).ncard
  have h := hc.isogeny qbar
  have pos : 0 < d := (Set.ncard_pos h.finite).mpr ⟨1,h.one_Z⟩
  have pow (z : c.Z qbar) : z.val ^ d = 1 := Residual.kernel_pow h.toIsHom z.prop
  obtain ⟨B,hB⟩ := exists_simultaneous_diagonal (fun z : c.Z qbar => z.val.val)
    (fun z => IsSS.of_pow (Nat.cast_ne_zero.mpr pos.ne') (congrArg Units.val (pow z)))
    (fun z w => (h.central z.prop w.prop.1).map (Units.coeHom _))
  have inv (y z) (hz : z ∈ c.Z ℂ) :
      dualTest d (y*z*gm emb B) = dualTest d (y*gm emb B) := by
    obtain ⟨x,hx,rfl⟩ := (hc.bijOn_Z emb).surjOn hz
    obtain ⟨s,hs⟩ := hB ⟨x,hx⟩
    let w := B⁻¹ * x * B
    have diag : w.val = diagonal s := by
      rw [show w = B⁻¹ * (x*B) from mul_assoc .., Units.val_mul, Units.val_mul,
        show x.val * B.val = _ from hs, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, ← map_mul, show x*B = B*w by simp [w,mul_assoc], map_mul, ← mul_assoc]
    apply dualTest_mul
    · have : w ^ d = 1 := by
        rw [show w = B⁻¹ * x * B⁻¹⁻¹ by simp [w], conj_pow,
          show x ^ d = 1 from pow ⟨x,hx⟩, mul_one, mul_inv_cancel]
      rw [← map_pow, this, map_one]
    · change w.val.map emb = _
      rw [diag]
      exact diagonal_map (map_zero _)
  choose p hp using fun i => descends hc.good.iso (fun y => dualTest d (y * gm emb B) i)
    ((dualTest_regular d i).comp (regular_id.mul regular_const))
    (dualTest_equivariant d B i) (fun y z hz => congrFun (inv y z hz) i)
  exact ⟨d,pos,B,p,fun hy i => hp i _ hy⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift

module

public import OAI.NumberTheory.Langlands.LatticeModifications.SextantHorizon
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicRead
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Test aboard
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

section
omit [ZeroCast k p] [PerfectRing k p]
variable {M N : QC X}
private lemma app_zero (f : M ⟶ N) {x : X A} {y : X B}
    (φ : A ⟶ B) (e : X.map φ x = y) :
    f.app y = 0 ↔ ∀ v, N.map φ e (f.app x v) = 0 := by
  constructor
  · intro h v; rw [← f.naturality,h]; rfl
  · intro h
    have : f.appL y = 0 := (M.isBC φ e).ext fun v => (f.naturality φ e v).trans (h v)
    exact funext (DFunLike.congr_fun this)

private abbrev movePi (φ : A ⟶ B) : (Fin n → A) →ₛₗ[φ.hom.toRingHom] Fin n → B :=
  piMapSL fun _ => φ.hom.toRingHom.toSemilinearMap

private lemma mat_zero (φ : A ⟶ B) (m : Matrix (Fin n) (Fin n) A) :
    φ.hom.toRingHom.mapMatrix m = 0 ↔
      ∀ v, movePi φ (Matrix.toLin' m v) = 0 := by
  have hm : IsBC (movePi (n:=n) φ) := IsBC.piMap (fun _ => IsBC.ringHom _)
  have h v : movePi φ (Matrix.toLin' m v) =
      Matrix.toLin' (φ.hom.toRingHom.mapMatrix m) (movePi φ v) :=
    funext (φ.hom.toRingHom.map_mulVec m v)
  rw [← Matrix.toLin'.map_eq_zero_iff]
  constructor
  · intro e v; rw [h,e]; rfl
  · exact fun t => hm.ext (fun v => (h v).symm.trans (t v))
end


variable [PerfectRing A p] [Finite E] {x : chain p k w A} {y : chain p k w B}
  {b : Polygon w} {g : Polygon.Input w A}

open scoped Pointwise

lemma Polygon.Read.lookout
    (r : b.Read (fun v => (b.arcLat x v).sub) WittVector.constantCoeff g)
    (φ : A ⟶ B) (e : (chain p k w).map φ x = y) :
    (b.horizon p k).app y = 0 ↔ φ.hom.toRingHom.mapMatrix (b.test 0 g) = 0 := by
  have hx := lat.pt_lattice ((b.wake p k).app x)
  have hy := lat.pt_lattice ((b.orbit p k 0).app x)
  have hh (u : (b.arcLat x 0).sub) :
      (b.dawn p k).map φ e (lat.residue hy u) = 0 ↔ movePi φ (r.frame 0 u) = 0 := by
    have hm : IsBC (movePi (n:=n) φ) := IsBC.piMap (fun _ => IsBC.ringHom _)
    have : RingHomCompTriple (WittVector.constantCoeff (p:=p)) φ.hom.toRingHom
        (φ.hom.toRingHom.comp WittVector.constantCoeff) := ⟨rfl⟩
    have l := ((b.dawn p k).isBC φ e).comp (τ := φ.hom.toRingHom) (lat.isBC_residue hy)
    have m := hm.comp (r.bc 0)
    rw [← (l.compare m).map_eq_zero_iff]
    exact (congrArg (· = 0) (l.compare_apply m u)).to_iff
  rw [app_zero _ φ e,mat_zero]

  constructor
  · intro h z
    obtain ⟨⟨u,hu⟩,rfl⟩ := (leg_p ..).frame_surj (r.bc (Fin.last _)) z
    rw [test,r.pre,← hh]
    have h' := hu
    rw [b.wake_last] at h'
    obtain ⟨v,hv,eq⟩ := h'
    rw [← b.horizon_residue hx hy ⟨v,hv⟩ _ eq.symm]
    exact h _
  · intro h z
    obtain ⟨v,rfl⟩ := lat.residue_surj hx z
    have hu : (p : WittVector p A) • v.val ∈ (b.arcLat x (Fin.last _)).sub := by
      rw [b.wake_last]
      exact ⟨v,v.2,rfl⟩
    rw [b.horizon_residue hx hy v ⟨_,r.anti (Fin.zero_le _) hu⟩ rfl,
      hh,← r.pre _ _ hu]
    exact h _

end OAI.NumberTheory.Langlands.LatticeModifications

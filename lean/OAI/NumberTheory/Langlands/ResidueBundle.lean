module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

public import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint

/-!
# Reduction bundle on the lattice space

This is the special case of `GhostSystem.Lat.red` on the discrete groupoid
with the trivial ghost system. For working with any test space (e.g., the
chain or atlas), working with `GhostSystem.Lat` directly may be easier.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k}

instance {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] [PerfectLocal p X] :
    PerfectLocal p (GD.discrete X).arr := ‹PerfectLocal p X›

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X : Space k} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

namespace lat

def lattice (x : lat p k n A) : Lat p n A :=
  (Lat.pt_bijective.surjective x).choose

lemma pt_lattice (x : lat p k n A) : (lattice x).pt = x :=
  (Lat.pt_bijective.surjective x).choose_spec

lemma lattice_pt (L : Lat p n A) : lattice L.pt = L :=
  Lat.pt_bijective.injective (pt_lattice _)

variable (p k n)

abbrev system := GhostSystem.trivial p (GD.discrete (lat p k n)) n

/-- Universal lattice. -/
def universal : (system p k n).Lat where
  atPt := lattice
  map φ x := Lat.pt_bijective.injective (by rw [Lat.pt_map,pt_lattice,pt_lattice])
  act a := Lat.gauge_one (p := p) (lattice a)

/-- Universal residue bundle. -/
abbrev red : QC (lat p k n) := (universal p k n).red.val

lemma hasRank_red : (red p k n).HasRank n :=
  (universal p k n).hasRank_red

variable {p k n}

lemma lattice_eq {x : lat p k n A} {L : Lat p n A} (h : L.pt = x) : L = lattice x :=
  Lat.pt_bijective.injective (h.trans (pt_lattice x).symm)

def residue {x : lat p k n A} {L : Lat p n A} (h : L.pt = x) :
    L.sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] (red p k n).obj x :=
  (lattice_eq h).symm ▸ (universal p k n).residue x

lemma isBC_residue {x : lat p k n A} {L : Lat p n A} (h : L.pt = x) :
    IsBC (residue h) := by
  obtain rfl := lattice_eq h
  exact (universal p k n).isBC_residue x

def redEquiv {x : lat p k n A} {L : Lat p n A} (h : L.pt = x) :
    L.Red ≃ₗ[A] (red p k n).obj x :=
  L.isBC_red.compare (isBC_residue h)

lemma redEquiv_red {x : lat p k n A} {L : Lat p n A} (h : L.pt = x) (v : L.sub) :
    redEquiv h (L.red v) = residue h v :=
  L.isBC_red.compare_apply (isBC_residue h) v

lemma map_residue {x : lat p k n A} {y : lat p k n B} {L : Lat p n A} {M : Lat p n B}
    (φ : A ⟶ B) (hx : L.pt = x) (hy : M.pt = y) (e : (lat p k n).map φ x = y)
    (v : L.sub) (w : M.sub)
    (h : ∀ i, w.val i = Ghost.map φ.hom.toRingHom (v.val i)) :
    (red p k n).map φ e (residue hx v) = residue hy w := by
  obtain rfl := lattice_eq hx
  obtain rfl := lattice_eq hy
  obtain rfl : w = (universal p k n).base φ e v := Subtype.ext (funext h)
  exact (universal p k n).map_proj _ (universal p k n).down_shrink.le φ e v

end lat

namespace GhostSystem.Lat

variable {G : GD X} {s : GhostSystem p G n} (L : s.Lat) [PerfectLocal p X]

/-- Underlying lattice map. -/
def classify : X ⟶ lat p k n :=
  PerfectLocal.lift p (fun x => (L.atPt x).pt) (fun φ x => by
    rw [← L.map,Lat.pt_map])

lemma classify_app (x : X A) : L.classify.app x = (L.atPt x).pt := by
  simp [classify]

variable [PerfectLocal p G.arr] (f : X ⟶ lat p k n)
  (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A), (L.atPt x).pt = f.app x)

include hf in
lemma exists_redIso :
    ∃ e : L.red.val ≅ (QC.pull f).obj (lat.red p k n),
      ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
        e.hom.app x (L.residue x v) = lat.residue (hf _ x) v := by
  let M := (QC.pull f).obj (lat.red p k n)
  let e {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
      L.red.val.obj x ≃ₗ[A] M.obj x :=
    (L.isBC_residue x).compare (lat.isBC_residue (hf _ x))
  have h {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v) :
      (e x).toLinearMap (L.residue x v) = lat.residue (hf _ x) v :=
    (L.isBC_residue x).compare_apply _ v
  obtain ⟨g,hg⟩ := QC.exists_perfectHom p (fun x => (e x).toLinearMap) (by
    intro A B _ _ x y φ k m
    obtain ⟨v,rfl⟩ := L.residue_surj x m
    have he : L.red.val.map φ k (L.residue x v) = L.residue y (L.base φ k v) :=
      L.map_proj ..
    rw [he,h,h]
    exact (lat.map_residue φ (hf _ x) (hf _ y) (by rw [← f.naturality,k]) v _
      (L.base_val φ k v)).symm)
  have : IsIso g := QC.isIso_of_perfect p _ fun _ _ x =>
    (show g.app x = e x from funext (hg x)) ▸ (e x).bijective
  exact ⟨asIso g,fun _ _ x v => (hg x _).trans (h x v)⟩

end GhostSystem.Lat
end OAI.NumberTheory.Langlands.LatticeModifications

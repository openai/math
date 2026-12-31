module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle
public import OAI.NumberTheory.Langlands.AG.Power

/-!
# Frobenius of ghost systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X Y : Space k} {G : GD X} {H : GD Y}
    {A B : CommAlgCat.{0} k}
    {s : GhostSystem p G n}

def GhostSystem.fr (s : GhostSystem p G n) (i : ℤ) : GhostSystem p G n where
  mat a := MatUnit.map (Ghost.map (pfrobPow _ p i)) (s.mat a)
  map φ a := by
    rw [s.map]
    apply Units.ext
    ext u v : 1
    change Ghost.map _ (Ghost.map _ _) = Ghost.map _ (Ghost.map _ _)
    rw [← RingHom.comp_apply, ← Ghost.map_comp, ← RingHom.comp_apply, ← Ghost.map_comp]
    exact congrArg (fun f => Ghost.map f _) (RingHom.ext fun _ => (map_pfrobPow ..).symm)
  comp _ _ _ := by rw [s.comp, map_mul]

def GhostSystem.Lat.fr (L : s.Lat) (i : ℤ) : (s.fr i).Lat where
  atPt x := (L.atPt x).map (pfrobPow _ p i)
  map φ x := by
    rw [← L.map,← Lat.map_comp,← Lat.map_comp]
    exact congrArg (fun f => (L.atPt x).map f)
      (RingHom.ext fun _ => map_pfrobPow ..)
  act a := (Lat.map_gauge ..).symm.trans (by rw [L.act])

lemma GhostSystem.Lat.fr_pull {f : Y ⟶ X} (u : H.Map G f) (L : s.Lat) (i : ℤ) :
    (L.fr i).pull u = (L.pull u).fr i := rfl

lemma GhostSystem.Lat.Down.fr {L M : s.Lat} {r} (h : L.Down r M) (i : ℤ) :
    (L.fr i).Down r (M.fr i) :=
  fun _ _ x => (h x).map _

lemma GhostSystem.Lat.Near.fr {L M : s.Lat} (i : ℤ) :
    L.Near M → (L.fr i).Near (M.fr i)
  | ⟨d,h⟩ => ⟨d, fun _ _ x => (h x).map (Lat.shrinkHom_map _)⟩


/-- Frobenius-semilinear comparison on perfect tests. -/
structure SemiCorr (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (i : ℤ) (E F : EQC G) where
  app {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    E.val.obj x →ₛₗ[pfrobPow A p i] F.val.obj x
  bc {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : IsBC (app x)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] {x : X A} {y : X B}
    (φ : A ⟶ B) (e : X.map φ x = y) (v : E.val.obj x) :
    F.val.map φ e (app x v) = app y (E.val.map φ e v)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a} (e : G.Edge a x y)
    (v : E.val.obj x) :
    F.act e (app x v) = app y (E.act e v)

namespace GhostSystem.Lat

open LatticeModifications.Lat
variable (L M : s.Lat) (i : ℤ) (h : M ≤ L)
  [PerfectRing A p] [PerfectRing B p]

lemma fr_le (h : M ≤ L) : M.fr i ≤ L.fr i :=
  fun _ _ x => Lat.map_mono _ (h x)

lemma fr_at (x : X A) :
    (Move.base p n (pfrobPow A p i)).act (L.atPt x) = (L.fr i).atPt x := by
  rw [Move.base_act]
  rfl

def frVec (x : X A) (v : (L.atPt x).sub) : ((L.fr i).atPt x).sub :=
  (Move.base ..).restrict (L.fr_at i x).le v

variable [PerfectRing k p] [PerfectLocal p X]

def frApp (x : X A) :
    (L.cell M h).obj x →ₛₗ[pfrobPow A p i]
      ((L.fr i).cell _ (L.fr_le M i h)).obj x :=
  ((L.fr i).quotEquiv ..).toLinearMap.comp
    (((Move.base ..).quotMap (L.fr_at i x).le (M.fr_at i x).le).comp
      (L.quotEquiv M h x).symm.toLinearMap)

lemma frApp_proj (x : X A) (v) :
    frApp L M i h x (L.proj M h x v) =
      (L.fr i).proj _ (L.fr_le M i h) x (L.frVec i x v) := by
  simp [proj_apply, frApp, frVec, Move.quotMap_quot]

variable [PerfectLocal p G.arr]

def frCorr :
    SemiCorr p i (L.quot M h) ((L.fr i).quot _ (L.fr_le M i h)) where
  app := L.frApp M i h
  bc x := (IsBC.bijective_iff.mpr (LinearEquiv.bijective _)).comp
    (((Move.base ..).isBC_quotMap (h _) (L.fr_at i x) (M.fr_at i x)).comp
      (IsBC.bijective_iff.mpr (LinearEquiv.bijective _)))
  map {A B} _ _ {x y} φ e v := by
    obtain ⟨v,rfl⟩ := L.surj_proj M h _ v
    rw [frApp_proj]
    change (cell ..).map _ _ _ = frApp _ _ _ _ _ ((cell ..).map _ _ _)
    rw [map_proj,map_proj,frApp_proj]
    congr 1
    apply Subtype.ext
    funext j
    change Ghost.map _ (Ghost.map _ _) = Ghost.map _ (Ghost.map _ _)
    rw [← RingHom.comp_apply,← Ghost.map_comp,← RingHom.comp_apply,← Ghost.map_comp]
    exact congrArg (fun f => Ghost.map f _) (RingHom.ext fun _ => map_pfrobPow ..)
  act e v := by
    obtain ⟨v,rfl⟩ := L.surj_proj M h _ v
    rw [frApp_proj,act_proj,act_proj,frApp_proj]
    congr 1
    apply Subtype.ext
    rw [changeBasis_val]
    change _ = Ghost.map _ ∘ (L.changeBasis e v).val
    rw [changeBasis_val]
    exact MatUnit.aut_map ..

lemma frCorr_proj (x : X A) (v) :
    (L.frCorr M i h).app x (L.proj M h x v) =
      (L.fr i).proj _ (L.fr_le M i h) x (L.frVec i x v) :=
  frApp_proj ..

end GhostSystem.Lat
end OAI.NumberTheory.Langlands.LatticeModifications


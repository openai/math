module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.GhostGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.LocalFrame
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Choosing a frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {n d : ℕ} {X Y Z : Space k} {G : GD X} {H : GD Z} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

structure Vest (L : s.Lat) where
  g {A : CommAlgCat.{0} k} [PerfectRing A p] : X A → MatUnit n (Ghost p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : X A) :
    g (X.map φ x) = MatUnit.map (Ghost.map φ.hom.toRingHom) (g x)
  eq {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    L.atPt x = LatGlue.lattice (g x)

namespace Vest

variable (v : Vest L)

def twist : GhostSystem p G n where
  mat a := (v.g (G.tgt.app a))⁻¹ * s.mat a * v.g (G.src.app a)
  map φ a := by simp [v.map,s.map]
  comp a b h := by simp [s.comp, h, mul_assoc]

def reg : s.ReGauge v.twist where
  mat x := (v.g x)⁻¹
  map φ x := by rw [v.map,map_inv]
  comm a := mul_inv_cancel_right _ _

lemma std (x : X A) : (L.gauge v.reg).atPt x = Lat.std .. := by
  change Lat.gauge (v.g x)⁻¹ (L.atPt x) = _
  rw [v.eq, LatGlue.lattice, ← Lat.gauge_mul, inv_mul_cancel, Lat.gauge_one]

variable (L)

def charts : OnPerfect p k where
  obj A _ := { t : X A × MatUnit n (Ghost p A) // L.atPt t.1 = LatGlue.lattice t.2 }
  map φ t := ⟨(X.map φ t.val.1, MatUnit.map (Ghost.map φ.hom.toRingHom) t.val.2), by
    dsimp; rw [← L.map,t.2,LatGlue.map_lattice]; rfl⟩
  map_id {A} _ t := by
    refine Subtype.ext (Prod.ext (X.map_id _) ?_)
    change MatUnit.map (Ghost.map (RingHom.id A)) _ = _
    rw [Ghost.map_id]; rfl
  map_comp φ ψ t := by
    refine Subtype.ext (Prod.ext (X.map_comp ..) ?_)
    change MatUnit.map (Ghost.map (ψ.hom.toRingHom.comp φ.hom.toRingHom)) _ = _
    rw [Ghost.map_comp]; rfl

variable [PerfectRing k p]

def proj : (charts L).raw ⟶ X :=
  (charts L).rawLift (fun t => t.val.1) (fun _ _ => rfl)

abbrev eval (z : (charts L).raw A) := ((charts L).rawEquiv A).symm z

def vest {H : GD (charts L).raw} (u : H.Map G (proj L)) : Vest (L.pull u) where
  g z := (eval L z).val.2
  map {A B} _ _ φ z := by
    have e : eval L ((charts L).raw.map φ z) = (charts L).map φ (eval L z) := by
      apply ((charts L).rawEquiv B).injective
      simp [eval, OnPerfect.rawEquiv_map]
    exact congrArg (fun t => t.val.2) e
  eq z := (eval L z).2

private lemma loc (x : X A) :
    ZLocal A (fun φ => ∃ z, (proj L).app z = X.map φ x) := by
  intro q
  obtain ⟨s,hs,h⟩ := LatGlue.locally_lattice (L.atPt x) q
  obtain ⟨g,hg⟩ := h (toAway s) (isUnit_toAway _)
  let y : (charts L).obj (AwayAlg s) := ⟨(_,g),(L.map (toAway s) x).symm.trans hg⟩
  obtain ⟨z,hz⟩ := ((charts L).rawEquiv (AwayAlg s)).symm.surjective y
  have e : (proj L).app z = X.map (toAway s) x := congrArg (fun t => t.val.1) hz
  exact Near.of_away hs (fun ψ => ⟨(charts L).raw.map ψ z, by simp [e]⟩)

lemma zar [PerfectLocal p X] : ZarSurj (proj L) := by
  intro A x
  refine ((PerfectLocal.zarEquiv (p := p)).surj x).bind ?_
  rintro B φ ⟨y,e⟩
  change X.map (core.proj p B) y = X.map φ x at e
  refine ((loc L y).base (core.proj p B)).mono ?_
  rintro C ψ ⟨z,h⟩
  exact ⟨z, by erw [h,X.map_comp,e,X.map_comp]⟩

end Vest

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe

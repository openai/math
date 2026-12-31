module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.LocalSystem
import OAI.NumberTheory.Langlands.LatticeModifications.Distance

/-! # Gauges of ghost local systems -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem
open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
variable {X Y : Space k} {G : GD X} {H : GD Y} {n : ℕ}

/-- Change of ghost basis intertwining two systems. -/
structure ReGauge (s t : GhostSystem p G n) where
  mat {A : CommAlgCat.{0} k} [PerfectRing A p] : X A → MatUnit n (Ghost p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : X A) :
    mat (X.map φ x) = MatUnit.map (Ghost.map φ.hom.toRingHom) (mat x)
  comm {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :
    t.mat a * mat (G.src.app a) = mat (G.tgt.app a) * s.mat a

variable {s t : GhostSystem p G n}

def ReGauge.pull (g : s.ReGauge t) {f : Y ⟶ X} (u : H.Map G f) :
    (s.pull u).ReGauge (t.pull u) where
  mat y := g.mat (f.app y)
  map φ y := by rw [f.naturality,g.map]
  comm a := by rw [← u.src,← u.tgt]; exact g.comm _

def Lat.gauge (g : s.ReGauge t) (L : s.Lat) : t.Lat where
  atPt x := _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lat.gauge (g.mat x) (L.atPt x)
  map φ x := by rw [Lat.map_gauge,L.map,g.map]
  act a := by rw [← Lat.gauge_mul,g.comm,Lat.gauge_mul,L.act]

namespace Lat

lemma Down.gauge {L M : s.Lat} {r} (h : L.Down r M) (g : s.ReGauge t) :
    Down r (L.gauge g) (M.gauge g) := fun _ _ x => (h x).gauge _

lemma Near.gauge {L M : s.Lat} (h : L.Near M) (g : s.ReGauge t) :
    Near (L.gauge g) (M.gauge g) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun _ _ x => (h x).map (Lat.shrinkHom_gauge _)⟩

end Lat

open Matrix LatticeModifications.Lat

private lemma map_aut {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (g : MatUnit n R) (h : MatUnit n S)
    (eq : ∀ x, MatUnit.aut h (f ∘ x) = f ∘ MatUnit.aut g x) :
    h = MatUnit.map f g := by
  apply Units.ext
  ext i j
  have a : f ∘ Pi.single j 1 = Pi.single j 1 := by
    ext z; simp [Pi.single_apply]
  have b := eq (Pi.single j 1)
  rw [← MatUnit.aut_map,a] at b
  simpa [MatUnit.aut_apply] using congrFun b i

def scaleGauge (s : GhostSystem p G n) (i : ℤ) : s.ReGauge s where
  mat _ := MatUnit.aut.symm (scale i)
  map φ _ := by
    apply map_aut
    intro x
    rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact (mapVec_scale _ _ x).symm
  comm _ := by
    apply MatUnit.aut.injective
    rw [map_mul,map_mul,MulEquiv.apply_symm_apply]
    apply LinearEquiv.ext
    intro x
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, scale_apply,scale_apply,map_smul]

lemma Lat.gauge_scale (i : ℤ) (L : s.Lat) :
    L.gauge (s.scaleGauge i) = L.shrink i := by
  ext1 A _ x
  change Lat.transport (MatUnit.aut (MatUnit.aut.symm (scale i))) (L.atPt x) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem

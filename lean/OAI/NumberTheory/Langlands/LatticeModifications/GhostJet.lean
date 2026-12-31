module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameAction
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard

/-! # Integral gauges as ghost gauges -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

variable {R S : Type} [CommRing R] [CommRing S]

/-- From full jets to ghost coefficients. -/
def Ghost.ofJet : JetRing p ⊤ R →+* Ghost p R :=
  (algebraMap _ _).comp JetRing.topEquiv.symm.toRingHom

@[simp] lemma Ghost.ofJet_of (x : WittVector p R) :
    ofJet (JetRing.of x) = algebraMap _ (Ghost p R) x :=
  congrArg _ (JetRing.topEquiv.symm_apply_apply x)

lemma Ghost.map_ofJet (f : R →+* S) (x : JetRing p ⊤ R) :
    map f (ofJet x) = ofJet (JetRing.map f x) := by
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  rw [ofJet_of, map_witt, JetRing.map_of, ofJet_of]

lemma Gauge.map_ofJet (f : R →+* S) (g : Gauge n E (JetRing p ⊤ R)) :
    map (Ghost.map f) (map Ghost.ofJet g) = map Ghost.ofJet (map (JetRing.map f) g) := by
  rw [← map_comp_apply, ← map_comp_apply]
  congr 2
  exact RingHom.ext (Ghost.map_ofJet f)

namespace Lat
variable [ZeroCast R p] [PerfectRing R p]

lemma gauge_witt_std (g : MatUnit n (WittVector p R)) :
    gauge (MatUnit.map (algebraMap _ _) g) (std p n R) = std p n R := by
  have le (a : MatUnit n (WittVector p R)) :
      gauge (MatUnit.map (algebraMap _ _) a) (std p n R) ≤ std p n R := by
    intro x hx
    obtain ⟨y, ⟨w,rfl⟩,rfl⟩ := (mem_transport ..).mp hx
    exact ⟨MatUnit.aut a w, (MatUnit.aut_map (algebraMap _ _) a w).symm⟩
  refine le_antisymm (le g) ?_
  have := (shrinkHom_gauge (MatUnit.map (algebraMap _ _) g)).mono (le g⁻¹)
  rwa [← gauge_mul, ← map_mul, mul_inv_cancel, map_one, gauge_one] at this

lemma gauge_ofJet_std (g : MatUnit n (JetRing p ⊤ R)) :
    gauge (MatUnit.map Ghost.ofJet g) (std p n R) = std p n R := by
  have : MatUnit.map Ghost.ofJet g = MatUnit.map (algebraMap _ (Ghost p R))
      (MatUnit.map JetRing.topEquiv.symm.toRingHom g) := by
    apply Units.ext
    ext i j
    rfl
  rw [this, gauge_witt_std]

end Lat

namespace ghostGauge
local notation "JTop" => Space.perfection p (jet p k n E ⊤)

variable (p k n E) in
def ofRawJet : (JTop).onCore p ⟶ Raw p k n E where
  app a := Gauge.map Ghost.ofJet ((perfection.proj p _).app a)
  naturality φ _ := (Gauge.map_ofJet (core.map p φ).hom.toRingHom _).symm

lemma isHom_ofRawJet : Gr.IsHom (ofRawJet p k n E) :=
  ⟨fun _ _ ↦ map_mul (Gauge.map _) _ _⟩

variable [PerfectLocal p ((jet p k n E ⊤).perfection p)]

variable (p k n E) in
/-- From integral gauges to all ghost gauges. -/
def ofJet : JTop ⟶ ghostGauge p k n E :=
  PerfectLocal.zarEquiv.desc (ofRawJet p k n E ≫ eta p k n E)

lemma coreProj_ofJet :
    (JTop).coreProj p ≫ ofJet p k n E = ofRawJet p k n E ≫ eta p k n E :=
  PerfectLocal.zarEquiv.comp_desc _

lemma isHom_ofJet : Gr.IsHom (ofJet p k n E) := by
  apply Gr.isHom_of_zarSurj (PerfectLocal.zarEquiv (p := p)).surj (isHom_coreProj _)
  rw [coreProj_ofJet]
  exact isHom_ofRawJet.comp isHom_eta

set_option backward.isDefEq.respectTransparency.types false in
lemma ofJet_pt [PerfectRing A p] (a : (JTop) A) :
    (ofJet p k n E).app a = pt (Gauge.map Ghost.ofJet ((perfection.proj p _).app a)) := by
  let φ := inv (core.proj p A)
  let a' : (JTop).onCore p A := (JTop).map φ a
  have e : ((JTop).coreProj p).app a' = a := by
    rw [coreProj_app]
    unfold a' φ
    rw [← map_comp, IsIso.inv_hom_id, map_id]
  conv_lhs => rw [← e, ← comp_app, coreProj_ofJet]
  exact congrArg (eta p k n E).app (Gauge.map_ofJet φ.hom.toRingHom _).symm

@[simp] lemma ofJet_std (a : (JTop) A) :
    (latSpace.ghostAc p k n E).act ((ofJet p k n E).app a) (latSpace.std p n E A) =
      latSpace.std p n E A := by
  funext i
  change (lat.ghostAc p k n i).act _ (lat.std p n A) = lat.std p n A
  refine LocEq.eq (ZLocal.mono ((PerfectLocal.zarEquiv (p := p)).surj a) ?_)
  rintro _ φ ⟨a',ha⟩
  rw [Gr.Ac.natural, ← Hom.naturality, lat.map_std, ← ha, ← comp_app,
    coreProj_ofJet, comp_app]
  exact (lat.ghost_eta i _ _).trans (congrArg _ (Lat.gauge_ofJet_std _))

end ghostGauge
end OAI.NumberTheory.Langlands.LatticeModifications

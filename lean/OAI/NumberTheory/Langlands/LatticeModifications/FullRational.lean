module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFull
public import OAI.NumberTheory.Langlands.LatticeModifications.Rational
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost

/-! # Rational gauge through a standard lattice -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}
open _root_.OAI.NumberTheory.Langlands.Witt

variable {A B : CommAlgCat.{0} k} [PerfectRing A p]

def ghostGauge.rat : Gauge n E (Laurent p A) →* ghostGauge p k n E A :=
  pt.comp Gauge.ghost

lemma ghostGauge.rat_map [PerfectRing B p] (φ : A ⟶ B) (g : Gauge n E (Laurent p A)) :
    rat (Gauge.map (Laurent.map φ.hom.toRingHom) g) = (ghostGauge ..).map φ (rat g) := by
  change pt _ = (ghostGauge ..).map φ (pt (Gauge.ghost g))
  rw [← pt_map]
  exact congrArg pt (funext fun i => Units.ext (Matrix.ext fun a b => (Ghost.map_laurent _ _).symm))

lemma ghostGauge.rat_injective : Function.Injective
    (rat (p := p) (A := A) (n := n) (E := E)) :=
  pt_injective.comp Gauge.ghost_inj

lemma ghostGauge.rat_F (σ : Equiv.Perm E) (g : Gauge n E (Laurent p A)) :
    rat (Gauge.F σ g) = fx σ (rat g) := by
  change pt _ = fx σ (pt (Gauge.ghost g))
  rw [fx_pt]
  exact congrArg pt (funext fun i => Units.ext (Matrix.ext fun a b => (Ghost.map_laurent _ _).symm))

lemma Lats.within_pt (a : ℕ) (x y : Lats p n E A) :
    Within a x.pt y.pt ↔ Within a x y := by
  refine ⟨?_, fun h => h.map shrinkHom_pt⟩
  rintro ⟨h,h'⟩
  rw [← shrinkHom_pt.shrink, pt_le] at h h'
  exact ⟨h,h'⟩

lemma Lats.commens_pt (x y : Lats p n E A) :
    Commens x.pt y.pt ↔ Commens x y :=
  exists_congr fun _ => within_pt ..

variable [Finite E]

lemma ghostGauge.commens_iff (g : ghostGauge p k n E A) :
    Commens ((latSpace.ghostAc ..).act g (latSpace.std p n E A)) (latSpace.std p n E A) ↔
      ∃ x, rat x = g := by
  obtain ⟨g,rfl⟩ := pt_bijective.surjective g
  rw [← Lats.pt_std, latSpace.ghost_pt, Lats.commens_pt, Lats.commens_gauge_std_iff]
  exact exists_congr fun x => pt_injective.eq_iff.symm

namespace uBranch

lemma full_rat_iff (u : uAtlas p k σ w ⊤ A) (h : u.base = latSpace.std p n E A)
    (b : Gauge n E (Laurent p A))
    (hb : (isoJet.fullGauge ..).app u.clutch = ghostGauge.rat b)
    (x : Gauge n E (Laurent p A)) :
    (∃ d, (atlas p k σ w ⊤ ⊤).app d = u ∧ (fullMarker ..).app d = ghostGauge.rat x) ↔
      x = Gauge.F σ x * b := by
  rw [full_range, h, hb, ghostGauge.commens_iff, ← ghostGauge.rat_F, ← map_mul,
    ghostGauge.rat_injective.eq_iff]
  exact and_iff_left ⟨_,rfl⟩

lemma full_rat (d : uBranch p k σ w ⊤ ⊤ A)
    (h : ((atlas ..).app d).base = latSpace.std p n E A) :
    ∃ x, ghostGauge.rat x = (fullMarker ..).app d := by
  have m := (full_range ((atlas ..).app d) ((fullMarker ..).app d)).mp ⟨d,rfl,rfl⟩
  rw [h, ghostGauge.commens_iff] at m
  exact m.2

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

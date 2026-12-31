module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Red
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Action by changes of ghost basis -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG Matrix

variable {n : ℕ} {E : Type} {R S : Type} [CommRing R] [CommRing S]

abbrev MatUnit (n : ℕ) (R : Type) [CommRing R] :=
  (Matrix (Fin n) (Fin n) R)ˣ

namespace MatUnit

/-- Action on column vectors. -/
def aut : MatUnit n R ≃* ((Fin n → R) ≃ₗ[R] (Fin n → R)) :=
  GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R _)

lemma aut_apply (g : MatUnit n R) (x : Fin n → R) :
    aut g x = g.val *ᵥ x := rfl

/-- Entrywise. -/
abbrev map (f : R →+* S) : MatUnit n R →* MatUnit n S :=
  Units.map f.mapMatrix.toMonoidHom

lemma aut_map (f : R →+* S) (g : MatUnit n R) (x : Fin n → R) :
    aut (map f g) (f ∘ x) = f ∘ aut g x :=
  funext fun i ↦ (f.map_mulVec g.val x i).symm

end MatUnit

variable {p : ℕ} [Fact p.Prime]

lemma Lat.Down.transport [ZeroCast R p] [PerfectRing R p] {L M : Lat p n R} {r}
    (h : Down r L M) (e : Aut p n R) :
    Down r (L.transport e) (M.transport e) := by
  simpa only [Move.ofAut_act] using (Move.ofAut e).down h

variable [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p]

namespace Lat
variable (g : MatUnit n (Ghost p R))

/-- Change ghost basis of a lattice. -/
def gauge (L : Lat p n R) : Lat p n R :=
  L.transport (MatUnit.aut g)

@[simp] lemma gauge_one (L : Lat p n R) : gauge 1 L = L := by simp [gauge]

lemma gauge_mul (h) (L : Lat p n R) : gauge (g*h) L = gauge g (gauge h L) := by
  simp only [gauge, map_mul, transport_mul]

lemma map_gauge (f : R →+* S) (L : Lat p n R) :
    map f (gauge g L) = gauge (MatUnit.map (Ghost.map f) g) (L.map f) :=
  map_transport _ _ _ _ (fun _ ↦ (MatUnit.aut_map _ _ _).symm)

lemma shrinkHom_gauge : ShrinkHom (gauge g) := shrinkHom_transport _

lemma Down.gauge {r} {L M : Lat p n R} (h : Down r L M) :
    Down r (gauge g L) (gauge g M) :=
  h.transport _

end Lat

variable (g : Gauge n E (Ghost p R))

namespace Lats

/-- Change ghost basis. -/
def gauge (x : Lats p n E R) : Lats p n E R :=
  fun i ↦ Lat.gauge (g i) (x i)

@[simp] lemma gauge_one (x : Lats p n E R) : gauge 1 x = x :=
  funext fun _ ↦ Lat.gauge_one _

lemma gauge_mul (h) (x : Lats p n E R) : gauge (g*h) x = gauge g (gauge h x) :=
  funext fun _ ↦ Lat.gauge_mul ..

lemma map_gauge (f : R →+* S) (x : Lats p n E R) :
    map f (gauge g x) = gauge (Gauge.map (Ghost.map f) g) (x.map f) :=
  funext fun _ ↦ Lat.map_gauge ..

lemma Edge.gauge {s} {x y : Lats p n E R} (h : Edge s x y) :
    Edge s (gauge g x) (gauge g y) :=
  h.map _ (fun _ _ _ _ h ↦ Lat.Down.gauge _ h)

end Lats

namespace Chain

variable {w : List (Step n E)}

/-- Change ghost basis. -/
def gauge (x : Chain p w R) : Chain p w R :=
  x.map _ (fun _ _ _ h ↦ Lats.Edge.gauge g h)

@[simp] lemma gauge_v (x : Chain p w R) (i) :
    (gauge g x).v i = Lats.gauge g (x.v i) := rfl

@[simp] lemma gauge_src (x : Chain p w R) :
    (gauge g x).src = Lats.gauge g x.src := rfl

@[simp] lemma gauge_tgt (x : Chain p w R) :
    (gauge g x).tgt = Lats.gauge g x.tgt := rfl

@[simp] lemma gauge_one (x : Chain p w R) : gauge 1 x = x :=
  Path.ext fun _ ↦ Lats.gauge_one _

lemma gauge_mul (h) (x : Chain p w R) : gauge (g*h) x = gauge g (gauge h x) :=
  Path.ext fun _ ↦ Lats.gauge_mul ..

lemma gauge_baseChange (f : R →+* S) (x : Chain p w R) :
    baseChange f (gauge g x) = gauge (Gauge.map (Ghost.map f) g) (x.baseChange f) :=
  Path.ext fun _ ↦ Lats.map_gauge ..

end Chain
end OAI.NumberTheory.Langlands.LatticeModifications

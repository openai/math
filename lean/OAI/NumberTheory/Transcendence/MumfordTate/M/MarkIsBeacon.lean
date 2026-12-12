module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSurvival
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# Beacon representatives

The integral classes coming from a beam, at the anchor. Recall that
a beam is given over enough of the disk to control all cusp transport.

The criterion of survival involves `Bright`, a predicate of nonvanishing
at the origin slot of a cubical family. We also record compatibility
of this test with base change at complex points.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {ι : Type} [LinearOrder ι] [Fintype ι]

section
variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ} {u : S ⟶ T}
variable {F : Cube ι ⥤ SFT S} {G : Cube ι ⥤ SFT T} {i : ℤ}

lemma bright_iff_base (x : (Cube.cell F).HB s ℤ i) :
    Bright x ↔ Cell.pullB s ℚ i (Cell.mapMap F (Cube.fromBaseOrigin ι))
      ((Cube.cell F).postS _ i (Int.castRingHom ℚ).toAddMonoidHom x) ≠ 0 := by
  rw [bright_iff, Cube.map_fromBaseOrigin, Cell.pullB,
      Cell.pullS_comp, LinearMap.comp_apply]
  exact (map_ne_zero_iff _ (Cell.pullBIso s ℚ i (Cell.mapSingleIso F _)).injective).symm

lemma bright_pullB (c : SFT.CartNat u F G) (h : u.pt s = t)
    (x : (Cube.cell G).HB t ℤ i) :
    Bright ((Cube.along c).pullB ℤ i h x) ↔ Bright x := by
  rw [bright_iff_base, bright_iff_base, Cell.Along.postS_pullB]
  unfold Cube.along
  rw [(Cell.comm_cartAlong c (Cube.fromBaseOrigin ι)).pullB ℚ i h]
  exact map_ne_zero_iff _ ((Cell.isCart_cartAlong _ c).bijective_pullB ℚ i h).1

end

namespace Stage

variable (S : Stage)
variable {k R : Type} [CommRing k] [Algebra ℚ k] [CommRing R]

/-- Evaluating a beam at a point. -/
def ray (s : k →+* ℂ) (x : k) (h : s x ∈ S.region) (y : S.BeamSpace R) :
    S.B s x R :=
  (S.ptChart (S.at_aff x)).pullB R S.r (Sp.qLine_map s x)
    ((S.atChart S.C.aff).evB R S.r (qProbe S.region) ⟨s x, h⟩ rfl y)

lemma ray_eq (s : k →+* ℂ) (x : k) (h : s x ∈ S.region) (y : S.BeamSpace R) :
    S.ray s x h y =
      (S.ptChart (S.at_aff x)).pullB R S.r (Sp.qLine_map s x)
        ((S.atChart S.C.aff).evB R S.r (qProbe S.region) ⟨s x, h⟩ rfl y) := rfl

abbrev hereRay (y : S.BeamSpace R) : S.hereB R :=
  S.ray (algebraMap ℚ ℂ) S.a S.anchor_region y

def IsBeacon (v : S.hereB ℤ) : Prop :=
  ∃ y, S.Beam y ∧ S.hereRay y = v

lemma bright_hereRay (y : S.BeamSpace ℤ) :
    Bright (S.hereRay y) ↔ Bright (S.flash y) :=
  bright_pullB (S.ptChartCart (S.at_aff S.a)) (Sp.qLine_map (algebraMap ℚ ℂ) S.a) (S.flash y)

end Stage

open Filter Topology

lemma Survival.eventually_isBeacon [Survival]
    {J : Type} [Fintype J] {n r : ℕ}
    (C : NcfLine (Cube (Fin n)) J ℚ) (b : C.Beacon r)
    {T : SchFT ℚ} (projT : IsProjective T.π) (w : CuspWitness b C.d T) :
    ∀ᶠ a in 𝓝[>] 0, ∀ ha : C.Anchors a,
      let S : Stage := { n := n, ι := J, C := C, r := r, beacon := b, a := a, anchor := ha }
      ∃ v : S.hereB ℤ, S.IsBeacon v ∧ Bright v := by
  filter_upwards [Survival.eventually C b projT w] with _ h
  intro ha S
  obtain ⟨y, hy, hb⟩ := h ha
  exact ⟨S.hereRay y, ⟨y, hy, rfl⟩, (S.bright_hereRay y).mpr hb⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M

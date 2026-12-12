module

public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Log.SNCDivisors
public import OAI.NumberTheory.Transcendence.Deep.Frob.Scheme
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
import OAI.NumberTheory.Transcendence.Geo.QC.Finite

/-!
# The log bundle for an SNC divisor

If the target prelog is trivial and there is a free chart in
coordinates on the source, the logarithmic differentials have
a basis made of dlog of those coordinates, supplemented by ordinary
dx on complementary coordinates.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence

open Module LogSch

namespace LogFam

variable {T : LogSch} (A : LogFam T)
variable {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ]
variable {x : A.X}
variable (ht : T.TrivialAt (A.π.hom x))
variable {z : ι → A.total.M x} {y : κ → A.X.Os x}
variable (hz : (A.log.stalk x).IsFreeChart z)
variable (c : A.π.hom.Chart x (Sum.elim (A.total.α x ∘ z) y))

def freeBasis : Basis (ι ⊕ κ) (A.X.Os x) (A.diff.stalk x).Omega :=
  (A.π.isCoord_free ht hz c).basis (hz.isCancel (A.total.isLog x))

lemma freeBasis_apply (j) :
    A.freeBasis ht hz c j =
      Sum.elim ((A.diff.stalk x).dlog ∘ z) ((A.diff.stalk x).dx ∘ y) j := by
  refine ((A.π.isCoord_free ht hz c).basis_apply (hz.isCancel (A.total.isLog x)) j).trans ?_
  cases j <;> rfl

lemma freeAt_of_free (ht : ∀ᶠ y in 𝓝 x, T.TrivialAt (A.π.hom y))
    (z : ι → A.log.Raw) (hz : ∀ i, A.log.RegAt x (z i))
    (hf : ∀ᶠ y in 𝓝 x, (A.log.stalk y).IsFreeChart (fun i => z i y))
    (c : A.π.hom.Coord x (fun i => A.total.α x (z i x))) :
    A.diff.omega.FreeAt x (Fin (A.π.hom.rdim x)) := by
  obtain ⟨t,hr,h⟩ := c.exists_chart_raw
  let q := Sum.elim (fun i => A.log.raw (z i)) t
  have qr : ∀ j, A.X.RegAt x (q j) := Sum.rec
    (fun i => A.X.regAt_𝒪.mp (PrelogSh.raw_regAt (hz i))) hr
  let atY (y : A.X) := Sum.elim (fun i => A.total.α y (z i y)) (fun j => t j y)
  have eq (y : A.X) : atY y = fun j => q j y := funext (by rintro (_ | _) <;> rfl)
  change A.π.hom.Chart x (atY x) at h
  let e := _root_.Finite.equivFinOfCardEq h.rdim.symm
  rw [eq] at h
  have nh : ∀ᶠ y in 𝓝 x, A.π.hom.Chart y (atY y) := by
    filter_upwards [h.eventually q qr] with y hy; rwa [eq]
  let s (j) : A.diff.omega.Raw := fun y =>
    Sum.elim (fun i => (A.diff.stalk y).dlog (z i y))
      (fun k => (A.diff.stalk y).dx (t k y)) j
  have hs : ∀ j, A.diff.omega.RegAt x (s j) := Sum.rec
    (fun i => A.diff.map_dlog.regAt (hz i))
    (fun j => A.diff.map_dx.regAt (A.X.regAt_𝒪.mpr (hr j)))
  refine ModSh.freeAt_iff_basis.mpr ⟨fun j => s (e.symm j), fun _ => hs _, ?_⟩
  filter_upwards [ht,hf,nh] with y ty fy cy
  exact ⟨(A.freeBasis ty fy cy).reindex e, fun j =>
    (Basis.reindex_apply _ _ _).trans (A.freeBasis_apply ty fy cy _)⟩

end LogFam

namespace LogSch

variable {X T : Scheme.{0}} {ι : Type} {D : ι → X.IdealSheafData}
variable (f : ofDivisors D ⟶ units T)

local notation "A" => LogFam.mk (ofDivisors D) f

lemma freeAt_ofDivisors {x : X} (h : f.hom.SNCAt x D) :
    (A).diff.omega.FreeAt x (Fin (f.hom.rdim x)) := by
  have := h.finite
  obtain ⟨z,hz⟩ := exists_raw_active_chart h
  have hx := hz.self_of_nhds
  exact (A).freeAt_of_free (.of_forall fun _ => trivialAt_units _ _) z
    (fun i => (hx.2.2.1 i).1) (hz.mono fun _ h => h.1) hx.2.1

lemma vb_ofDivisors (h : f.hom.SNC D) : (A).diff.omega.VB :=
  fun x => (freeAt_ofDivisors f (h.sncAt x)).vbAt

lemma hasCoord_ofDivisors (h : f.hom.SNC D) : f.HasCoord := by
  refine Hom.HasCoord.of_free (fun _ => trivialAt_units _ _) fun x => ?_
  have := h.finite
  obtain ⟨z,hz,c,-⟩ := exists_active_chart (h.sncAt x)
  exact ⟨_, inferInstance, z, hz, c⟩

end LogSch
end OAI.NumberTheory.Transcendence

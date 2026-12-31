module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Projector
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.PostBox

/-!
# Lamp calculations and area contacts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

namespace Projector

variable (P : Projector S D m)

abbrev badge (j : P.R.Slot) : D.price := (P.hire.leaf j).1
abbrev col (j : P.R.Slot) : Col := (P.badge j).val.col

lemma col_mem (j : P.R.Slot) : P.col j ∈ D.f := by
  rw [← D.toLivery.hull_face]
  exact Finset.mem_image_of_mem _ (D.price_sub (P.badge j).prop)

def trigger (hf : D.f ⊆ f) (g : Offset S.n F) (j : P.R.Slot) : Trigger S f :=
  ⟨⟨P.col j, hf (P.col_mem j)⟩, P.hire.variant j, g, P.hire.recut j⟩

end Projector

namespace Antenna

open FieldSetup Scope Quake

variable [GenericKit.{0}] (a : Antenna S B b f t)

abbrev focus {i} (c : a.Center i) : (a.s.q i).Pair := c ⟨a.s.j,a.has⟩

variable {i : a.I} (h : a.s.Wears D) (P : Projector S D (a.s.m D i))

abbrev read (x : a.s.sites D i) : (a.s.q i).Pair := x.pair h.slot

lemma read_lamp (c : a.Center i) (g) :
    a.read h (a.lamp c h g) = (a.focus c).offset g := rfl

abbrev film (x : a.s.sites D i) := P.hire.film (a.s.music D i x)

abbrev tone (j : P.R.Slot) := (a.s.T i).colors (P.col j)
abbrev dial (j : P.R.Slot) := S.dial (a.tone P j) (P.hire.variant j)

include h

lemma col_mem (j : P.R.Slot) : P.col j ∈ a.s.f :=
  h.face ▸ P.col_mem j

lemma slot_eq (j : P.R.Slot) : (P.col j).1 = a.s.j := by
  have : (P.col j).1 ∈ a.s.f.slots :=
    Finset.mem_image_of_mem _ (a.col_mem h P j)
  simpa [a.s.slots] using this

lemma film_path (x : a.s.sites D i) (j) :
    a.film P x j =
      (((a.read h x).site false).offset (x.offset (P.badge j))).path
        (a.dial P j) (P.R.summand j.1) (P.hire.recut j) := by
  let r : D.hull.slots :=
    ⟨(P.col j).1, Finset.mem_image_of_mem _ (D.price_sub (P.badge j).2)⟩
  change (((x.pair r).site ((a.s.T i).side (P.col j))).offset
    (x.offset (P.badge j))).path (a.dial P j) (P.R.summand j.1) (P.hire.recut j) = _
  rw [a.s.sideT i (P.col j) (a.slot_eq h P j),
      show r = h.slot from Subtype.ext (a.slot_eq h P j)]
  rfl

lemma lamp_path (c : a.Center i) (g j) :
    a.film P (a.lamp c h g) j =
      (((a.focus c).site false).offset g).path
        (a.dial P j) (P.R.summand j.1) (P.hire.recut j) := by
  rw [a.film_path h, a.read_lamp,
      show (a.lamp c h g).offset (P.badge j) = 1 from rfl, Site.offset_one]
  rfl

lemma trigger (c : a.Center i) (hf : D.f ⊆ f) (g j) :
    (P.trigger hf g j).path c (P.R.summand j.1) = a.film P (a.lamp c h g) j := by
  rw [a.lamp_path h]
  let r : f.slots := (P.trigger hf g j).slot
  change (((c r).site ((a.s.T i).side (P.col j))).offset g).path (a.dial P j)
    (P.R.summand j.1) (P.hire.recut j) = _
  rw [a.s.sideT i _ (a.slot_eq h P j),
    show r = ⟨_,a.has⟩ from Subtype.ext (a.slot_eq h P j)]

structure Admitted (c : a.Center i) (d : ℝ) (x : a.s.sites D i) (g : Offset S.n F) : Prop where
  on : a.On i c
  crowd : x ∈ a.crowd D i d
  mem : g ∈ a.s.blot.mask
  label : (a.read h x).label = a.s.blot.addr g
  contact : (a.s.q i).Contact a.s.blot.w d ((a.read h x).string false) ((a.focus c).string false)
  pos : 0 < d

lemma admitted {c : a.Center i} (hc : a.On i c)
    {d} (hd : 0 < d) {x} (hx : x ∈ a.crowd D i d) :
    ∃ g, a.Admitted h c d x g := by
  have mem : a.read h x ∈ a.s.blotter.zone i d := hx.1.choose_spec
  rw [a.s.blotter.zone_of hc.1] at mem
  obtain ⟨con,g,hg,e⟩ := mem
  exact ⟨g,hc,hx,hg,e.symm, Tags.String.Contact.symm con,hd⟩

omit h in
lemma addr_label {g} (x : (a.s.q i).Site false) (h : x.label = a.s.blot.addr g) (z) :
    (x.offset z).label = a.s.blot.addr (g*z) := by
  change (Offset.adel z)⁻¹ • x.label = _
  rw [h]
  simp [Blot.addr, mul_smul]

lemma see [HaveKinematics] {c : a.Center i} {d x g} (hx : a.Admitted h c d x g)
    (φ : Offset S.n F) (j : P.R.Slot)
    (ho : Ordered a.o.p a.s.shape false (a.tone P j))
    {u} (hu : 0 < u)
    (hv : ∀ z, u * Real.exp (P.hire.recut j) * S.clock.speed (a.dial P j).color z ≤
      a.s.blot.w z * d) :
    (a.film P x j).See (a.film P (a.lamp c h φ) j)
      (S.move (P.R.summand j.1) ((a.drift i * φ)⁻¹ * (g * x.offset (P.badge j)))) u := by
  rw [a.lamp_path h,a.film_path h]
  let A := a.s.shape.arr false
  have speed := A.boxSpeed_fast a.o.p.2.pos a.s.native
  let dep := fun z => A.boxSpeed a.o.p a.s.blot.w z * d
  refine Site.see_box (q := a.s.q i) (depth := dep) ?_ (mul_pos (speed.pos _) hx.pos) ?_
    (a.l.kinematics.sorted (subset_closure ho) _) hu ?_ _
  · exact hx.contact
  · have hc : ((a.focus c).site false).label = a.s.blot.addr (a.drift i) := hx.on.2
    rw [a.addr_label ((a.read h x).site false) hx.label,
      a.addr_label _ (a.addr_label _ hc φ), mul_inv_cancel_left]
  · intro z
    change _ ≤ A.boxSpeed _ _ (A.profile.outIdx z) * _
    rw [A.boxSpeed_out]
    exact hv _

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoColor
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Colors for zero-jump neighbors

The scalar jump is already read on the change group over the periodic
field. Color plaques to separate neighbors when this jump vanishes.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands Topology.Langlands

open Set Filter _root_.Topology _root_.OAI.NumberTheory.Langlands.Witt

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

lemma jump_eq (j : l.J) :
    l.jump j = ∑ᶠ e, Residual.degree (J.gauge j e) := by
  let K := Tilt p (Cp p)
  have red : Gauge.map (Frame.red p K) (l.field.gauge j) = J.gauge j := by
    ext e i r
    change Frame.red p K (Frame.of (Laurent.map (CpUnram.resLift p)
      ((J.gauge j e).val i r))) = _
    rw [Frame.red_of, ← RingHom.comp_apply, ← Laurent.map_comp,
      show (unitBall.residue K).comp (CpUnram.resLift p) = RingHom.id _ from
        RingHom.ext (CpUnram.residue_resLift p), Laurent.map_id]
    rfl
  rw [jump,vertexDeg_eq,Coset.redDegree_mk, ← red]
  rfl

variable [HaveLocale]

lemma jump_compact {H : Type*} [Group H] [TopologicalSpace H] (f : H →* l.J)
    (hf : Continuous f) {K : Subgroup H} (hK : IsCompact (K : Set H)) {x} (hx : x ∈ K) :
    l.jump (f x) = 0 := by
  obtain ⟨y,hy,h⟩ := hK.exists_isMaxOn ⟨_,hx⟩ (l.jump_continuous.comp hf).continuousOn
  have h₁ : l.jump (f (x*y)) ≤ l.jump (f y) := h (K.mul_mem hx hy)
  have h₂ : l.jump (f (x⁻¹*y)) ≤ l.jump (f y) := h (K.mul_mem (K.inv_mem hx) hy)
  simp only [map_mul,jump_mul,map_inv,jump_inv] at h₁ h₂
  omega


variable [HaveBridge] {I : Type} [Fintype I] [DecidableEq I]

lemma colorable {K : Subgroup (I → l.J)} (hK : IsCO K) {O : Set (I → l.J)}
    (ho : IsCompact O) (hz : ∀ x ∈ O, ∀ i, l.jump (x i) = 0) :
    letI := (l.setting I).action
    (l.setting I).plaques.Colorable K (O \ (K : Set _)) := by
  let := l.action
  let := Plaque.piAction l.J (MGL.AutoSpace S.n F) I
  apply (l.geometry_OK.pi I).colorable hK ho
  rintro d _ ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz',rfl⟩ v e
  change x*y*z ∈ K
  suffices h : x*y*z = 1 from h.symm ▸ K.one_mem
  funext i
  have hk a := l.jump_compact (Pi.evalMonoidHom _ i) (continuous_apply i) hK.isCompact (x := a)
  exact (l.jump_free (d i) ((x*y*z) i) (by
    rw [Pi.mul_apply,Pi.mul_apply,jump_mul,jump_mul,hz y hy]
    rw [show l.jump (x i) = 0 from hk x hx, show l.jump (z i) = 0 from hk z hz']
    simp) (v i) (congrFun e i)).1

lemma portrait (I : Type) [Fintype I] [DecidableEq I] :
    (l.setting I).Portrait :=
  fun _ hK _ ho hz => l.colorable hK ho fun _ hx i => (l.jump_eq _).trans (hz _ hx i)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

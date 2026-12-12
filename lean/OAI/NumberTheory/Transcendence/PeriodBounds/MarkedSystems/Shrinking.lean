module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
public import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Shrinking

Pointed principal localization ("around the anchor").
Uses and adapts GeometricPeriods (simultaneous version over all embeddings).
For `Inlet` and `Principal`, see GeometricPeriods.Core.Bases.

Also: refining desks, and syntax of finite étale cofinality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {H J L : Hall}

namespace Hom

lemma Principal.etale {f : Hom H J} (h : f.Principal) : f.ψ.Etale := by
  obtain ⟨r,h⟩ := h
  let := f.ψ.toAlgebra
  have := h.away
  exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)

/-- Principal cancellation. -/
lemma Inlet.of_comp {f : Hom J L} (hf : f.Principal) {g : Hom H J}
    {r : L.A} (h : (f.comp g).Inlet r) : g.Inlet (f.ψ r) := by
  refine ⟨h.field.trans hf.field.symm, ?_⟩
  obtain ⟨s,hf⟩ := hf
  let := f.ψ.toAlgebra
  let := g.ψ.toAlgebra
  let := (f.comp g).ψ.toAlgebra
  have : IsScalarTower L.A J.A H.A := .of_algebraMap_eq' rfl
  have := hf.away
  have := h.away
  have : IsLocalization.Away (algebraMap L.A H.A s) H.A :=
    IsLocalization.away_of_isUnit_of_bijective _ (hf.unit.map g.ψ) Function.bijective_id
  exact IsLocalization.Away.commutes J.A H.A H.A s r

lemma Principal.of_comp {f : Hom J L} (hf : f.Principal) {g : Hom H J}
    (h : (f.comp g).Principal) : g.Principal := by
  obtain ⟨_,h⟩ := h
  exact (Inlet.of_comp hf h).principal

lemma Principal.pt_injective {f : Hom H J} (h : f.Principal) :
    Function.Injective f.pt := by
  obtain ⟨r,h⟩ := h
  let := f.ψ.toAlgebra
  have := h.away
  intro x y e
  have : x.toRingHom = y.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers r) (congrArg Sol.toRingHom e)
  have := DFunLike.congr_fun this
  exact Sol.ext this

variable {K : Hall}

-- Adapting the (private) lemma in GeometricPeriods.Core.Bases.
-- As PeriodSystems.MarkedBase Probe.Hom.liftAway
theorem Inlet.factor {p : Hom K J} {r : J.A} (hp : p.Inlet r) (f : Hom H J)
    (h : IsUnit (f.ψ r)) : ∃ g : Hom H K, p.comp g = f := by
  let := p.ψ.toAlgebra
  have := hp.away
  let t : K.A →+* H.A := IsLocalization.Away.lift r h
  have ht (z : J.A) : t (p.ψ z) = f.ψ z := IsLocalization.Away.lift_eq ..
  have e : K.E ≤ H.E := hp.field.le.trans f.le
  have he (z : K.E) :
      t (algebraMap K.E K.A z) = algebraMap H.E H.A (IntermediateField.inclusion e z) := by
    have h' (y : J.E) :
        t (algebraMap K.E K.A (IntermediateField.inclusion p.le y)) =
          algebraMap H.E H.A (IntermediateField.inclusion f.le y) := by
      rw [← p.comm, ht, f.comm]
    exact h' (IntermediateField.inclusion hp.field.le z)
  exact ⟨⟨t, e, he⟩, Hom.ext (RingHom.ext ht)⟩

end Hom

namespace Pass

lemma factor {p : Pass J L} {r : L.A} (hp : p.Inlet r) (ep : p.Pointed)
    (f : Pass H L) (hf : f.Pointed) (h : IsUnit (f.ψ r)) :
    ∃ g : Pass H J, g.Pointed ∧ p.comp g = f := by
  obtain ⟨g,e⟩ := hp.factor f.toHom h
  have z' : g.Anchored :=
    hp.principal.pt_injective (show (p.toHom.comp g).pt _ = _ from by
      rw [e,hf.anchored,ep.anchored])
  obtain ⟨g,rfl,z⟩ := z'.exists_pointed
  exact ⟨g,z,Pass.eq e H.zero ((ep.comp z).trans hf.symm)⟩

end Pass

open GeometricPeriods (Tin)

lemma Pass.inlet_mark [Tin] (s : H.Mark) (r : H.A) (hr : H.loc s r ≠ 0) :
    ∃ (J : Hall) (f : Pass J H), f.Inlet r ∧ f.lift J.zero = s := by
  obtain ⟨J,g,h⟩ := Tin.inlet H r (fun e => hr (by rw [e,map_zero]))
  have : H.loc s ∈ Set.range g.pt := by rw [h.range_pt]; exact hr
  obtain ⟨x,e⟩ := this
  let J' : Hall := {J with a := x}
  let g' : Hom J' H := {g with}
  have h' : g'.Inlet r := ⟨h.field,h.away⟩
  obtain ⟨f,e1,e2⟩ := g'.through J'.zero s (by rw [J'.loc_zero]; exact e)
  exact ⟨_,f,e1.symm ▸ h',e2⟩

lemma Pass.inlet [Tin] (r : H.A) (hr : H.a r ≠ 0) :
    ∃ (J : Hall) (f : Pass J H), f.Inlet r ∧ f.Pointed :=
  Pass.inlet_mark H.zero r (by simpa using hr)

/-- There exists a pointed principal open with this property. -/
def Around (H : Hall) (P : ∀ {J : Hall}, Pass J H → Prop) : Prop :=
  ∃ (J : Hall) (f : Pass J H), f.Pointed ∧ f.Principal ∧ P f

namespace Around

variable {P Q : ∀ {J : Hall}, Pass J H → Prop}

lemma of_id (h : P (.id H)) : Around H P :=
  ⟨_,_,.id,Hom.Principal.id,h⟩

lemma inlet [Tin] (r : H.A) (hr : H.a r ≠ 0) : Around H (fun f => f.Inlet r) := by
  obtain ⟨_,f,e,h⟩ := Pass.inlet r hr
  exact ⟨_,f,h,e.principal,e⟩

lemma mono (h : Around H P)
    (m : ∀ {J : Hall} (f : Pass J H), f.Pointed → f.Principal → P f → Q f) :
    Around H Q := by
  obtain ⟨_,f,e,i,p⟩ := h
  exact ⟨_,f,e,i,m f e i p⟩

lemma comp {f : Pass J H} (e : f.Pointed) (i : f.Principal)
    (h : Around J (fun g => P (f.comp g))) : Around H P := by
  obtain ⟨_,g,d,j,p⟩ := h
  exact ⟨_,_,e.comp d,i.comp j,p⟩

lemma bind (h : Around H P)
    (m : ∀ {J : Hall} (f : Pass J H), f.Pointed → f.Principal → P f →
      Around J (fun g => Q (f.comp g))) : Around H Q := by
  obtain ⟨_,f,e,i,p⟩ := h
  exact comp e i (m f e i p)

variable [Tin]

/-- Base change of an anchor neighborhood. -/
lemma factor {f : Pass J H} (e : f.Pointed) (i : f.Principal)
    (g : Pass L H) (d : g.Pointed) :
    Around L (fun {K} p => ∃ q : Pass K J, q.Pointed ∧ f.comp q = g.comp p) := by
  obtain ⟨r,i⟩ := i
  have h : L.a (g.ψ r) ≠ 0 := by
    rw [← Hom.pt_apply,d.anchored,← e.anchored]
    exact (i.unit.map J.a).ne_zero
  exact (inlet _ h).mono (fun p ep _ j => Pass.factor i e _ (d.comp ep) j.unit)

lemma pull (h : Around H P)
    (m : ∀ {J L : Hall} (f : Pass J H), f.Pointed → f.Principal → P f →
       ∀ g : Pass L J, g.Pointed → P (f.comp g))
    (g : Pass L H) (d : g.Pointed) :
    Around L (fun p => P (g.comp p)) := by
  obtain ⟨_,f,e,i,hf⟩ := h
  apply (factor e i g d).mono
  rintro K p _ _ ⟨q,eq,he⟩
  rw [← he]
  exact m f e i hf q eq

lemma and (h : Around H P) (k : Around H Q)
    (m : ∀ {J L : Hall} (f : Pass J H), P f →
       ∀ g : Pass L J, g.Pointed → g.Principal → P (f.comp g))
    (n : ∀ {J L : Hall} (f : Pass J H), Q f →
       ∀ g : Pass L J, g.Pointed → g.Principal → Q (f.comp g)) :
    Around H (fun f => P f ∧ Q f) := by
  obtain ⟨_,f,e,i,p⟩ := h
  apply k.bind
  intro J g d j q
  apply (factor e i g d).mono
  rintro L y ey iy ⟨x,ex,he⟩
  have z : (f.comp x).Principal := by rw [he]; exact j.comp iy
  exact ⟨he ▸ m f p x ex (i.of_comp z), n g q y ey iy⟩

end Around

variable {K : IntermediateField ℚ ℂ}

lemma Around.desk {D : Desk K} {P : ∀ {J : Hall}, Pass J D → Prop}
    (h : Around D P) :
    ∃ E : Desk K, ∃ i : D ≤ E, (Desk.arrow i).Principal ∧ P (Desk.arrow i) := by
  obtain ⟨J,f,e,⟨r,j⟩,p⟩ := h
  let := f.ψ.toAlgebra
  have := j.away
  have hr : IsUnit (D.val r) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ D.inj).mpr j.ne)
  let v : J.A →+* K := IsLocalization.Away.lift r hr
  have hv (a) : v (algebraMap D.A J.A a) = D.val a :=
    IsLocalization.Away.lift_eq r hr a
  have vi : Function.Injective v := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r) v).mpr fun a b => ?_
    rw [hv,hv,D.inj.eq_iff]
    exact j.principal.injective.eq_iff
  have ve : (algebraMap K ℂ).comp v = J.a.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    refine RingHom.ext (fun a => ?_)
    simp only [RingHom.comp_apply, hv]
    change (_ : ℂ) = f.pt J.a a
    rw [e.anchored]
    exact D.eq _
  let := D.val.toAlgebra
  let := v.toAlgebra
  have := D.algebraic
  have : IsScalarTower D.A J.A K := .of_algebraMap_eq (fun a => (hv a).symm)
  have va : Algebra.IsAlgebraic J.A K :=
    .extendScalars (R := D.A) j.principal.injective
  let E : Desk K := ⟨J,v,vi,DFunLike.congr_fun ve,va⟩
  have i : D ≤ E := Desk.le_iff.mpr ⟨f,e,j.principal.etale⟩
  have ef : Desk.arrow i = f :=
    Desk.pass_eq ((Desk.arrow_zero i).trans e.symm)
  refine ⟨E,i,?_⟩
  rw [ef]
  exact ⟨j.principal,p⟩

lemma Desk.inlet [Tin] (D : Desk K) {r : D.A} (hr : r ≠ 0) :
    ∃ E : Desk K, ∃ i : D ≤ E, (arrow i).Inlet r := by
  obtain ⟨E,i,-,j⟩ := (Around.inlet r ((map_ne_zero_iff _ D.generic).mpr hr)).desk
  exact ⟨E,i,j⟩

/-- Any refinement becomes finite étale over a base principal open. -/
class Almanac : Prop where
  cofinalFE {K : IntermediateField ℚ ℂ} {D E : Desk K} (i : D ≤ E) :
    ∃ D' E' : Desk K, ∃ (r : D.A) (u : D ≤ D') (v : E ≤ E') (i' : D' ≤ E'),
      (Desk.arrow u).Inlet r ∧ (Desk.arrow v).Inlet ((Desk.arrow i).ψ r) ∧
      (Desk.arrow i').ψ.Finite

open Filter

lemma Desk.eventually_field [Calendar] (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] (h : E ≤ K) :
    ∀ᶠ D : Desk K in atTop, E ≤ D.E := by
  let H : Hall :=
    { E := E
      A := E
      smooth := {}
      geometric F _ _ := (Algebra.TensorProduct.lid E F).injective.isDomain _
      a := ⟨algebraMap E ℂ, fun _ => rfl⟩ }
  have mem (x : H.A) : H.loc H.zero x ∈ K := by
    rw [H.loc_zero]
    exact h (show ((show E from x) : ℂ) ∈ E from x.prop)
  filter_upwards [Desk.eventually_through H H.zero mem] with D t
  exact t.choose.le

open IntermediateField in
lemma Calendar.eventually_NF [Calendar] [IsAlgClosed K] (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] :
    ∀ᶠ D : Desk K in atTop, E ≤ D.E := by
  apply Desk.eventually_field
  refine (le_algebraicClosure ℚ ℂ E).trans ?_
  -- As in OAI.NumberTheory.Transcendence.IteratedPeriods.Tower
  rw [← acl_bot]
  exact (acl_mono (bot_le (a := K))).trans_eq (acl_eq_self _)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

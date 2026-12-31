module

public import OAI.NumberTheory.Langlands.PlacePt.DOn
public import OAI.NumberTheory.Langlands.GoodContact

/-!
# Place contacts on motions

Basic interface (P2 §20).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

/-- Contact data, equivariant for conjugation and satisfying the basic laws. -/
class HasContact (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] where
  val : PlacePt K → Measure (TimeGroup K)
  good (x) : GoodContact (x.D : Set _) (val x)
  equivariant (z : TimeGroup K) (x) :
    val (z • x) = (val x).map (fun y => z * y * z⁻¹)

namespace PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] (x : PlacePt K)

/-- Local contact at a point over a rational place. -/
def contact : Measure (TimeGroup K) := HasContact.val x

lemma good_contact : GoodContact x.D x.contact := HasContact.good x

lemma contact_smul (z : TimeGroup K) :
    (z • x).contact = x.contact.map (fun y => z * y * z⁻¹) :=
  HasContact.equivariant z x

instance : SigmaFinite x.contact := x.good_contact.finite.sigmaFinite

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (q : K →ₜ* G)

/-- Pushforward of the contact away from 1, to any level. -/
def contactOn : Measure (TimeGroup G) :=
  mapOffOne (TimeGroup.map q) x.contact

lemma contactOn_id : x.contactOn (ContinuousMonoidHom.id K) = x.contact :=
  x.good_contact.finite.map_id

variable [BorelSpace G] [SecondCountableTopology G]

lemma contactOn_comp {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [T2Space H] [BorelSpace H] [SecondCountableTopology H] (r : G →ₜ* H) :
    x.contactOn (r.comp q) = mapOffOne (TimeGroup.map r) (x.contactOn q) :=
  mapOffOne_comp (TimeGroup.map q).continuous.measurable
    (TimeGroup.map r).continuous.measurable (map_one (TimeGroup.map r)) _

variable [T2Space G] [IsTopologicalGroup G]

lemma good_contactOn : GoodContact (x.DOn q) (x.contactOn q) :=
  x.good_contact.push q

lemma contactOn_smul (z : TimeGroup K) :
    (z • x).contactOn q = (x.contactOn q).map
      (fun y => TimeGroup.map q z * y * (TimeGroup.map q z)⁻¹) := by
  let f := TimeGroup.map q
  have hm : Measurable f := f.continuous.measurable
  have hu : Measurable (fun y => f z * y * (f z)⁻¹) := by fun_prop
  have he : f ∘ (fun y => z * y * z⁻¹) = (fun y => f z * y * (f z)⁻¹) ∘ f := by
    funext; simp
  unfold contactOn
  rw [mapOffOne_eq_restrict_map hm.aemeasurable, mapOffOne_eq_restrict_map hm.aemeasurable]
  rw [contact_smul, Measure.map_map hm (by fun_prop), he,
    GoodContact.map_restrict_compl _ hu (by simp [mul_inv_eq_one]), Measure.map_map hu hm]

instance [CompactSpace G] : SigmaFinite (x.contactOn q) :=
  (x.good_contactOn q).finite.sigmaFinite

end PlacePt

end OAI.NumberTheory.Langlands

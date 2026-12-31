module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dials
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SitePrimitive
public import OAI.NumberTheory.Langlands.LFieldCountable
public import OAI.NumberTheory.Langlands.OCRealization

/-!
# Ordinary horizontal binary axes and brackets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC ArithmeticIntersections.Toric Filter

variable {F E : LField} {P Q : Site} {ζ η : DyadRoot}

def xy (F : LField) (P : Site) : F × F := (P.den' F, P.num' F)

def unitAt (F : LField) (ζ : DyadRoot) : F := DyadRoot.eval' F ζ

open LField

variable {s : Scale} {B : Base} (r : Realization s B)

abbrev shelf (a : ℝ) := r.obj (bin s a)

def jet (a : ℝ) (p : F × F) (t : ℝ) : (shelf r a).Cut :=
  (r.map (bin s a) (bin s (a - max t 0)) (linM s a (a - max t 0) p (max t 0))).ker

@[implicit_reducible]
def axes : Axes B.R := fun a =>
  { E := shelf r a
    pkt := fun P => jet r a (xy (gen P.num) P)
    head := fun t => r.map (F := ⊥) (bin s a) (bin s a) (headM s a t)
    rot := fun ζ =>
      r.map (bin s a) (bin s a) (rotM s a (unitAt (gen (DyadRoot.eval ζ)) ζ)) }

def brackets : BrPkt (axes r) := fun a b q t =>
  (r.map (F := ⊥) (pair s a b) (pair s (a - t) (b - q * t))
    (brM s a b (a - t) (b - q * t) q t)).ker


lemma site_over : P.Over F ↔ gen P.num ≤ F :=
  mem_subfield.trans gen_le.symm

lemma root_over : DyadRoot.Over ζ F ↔ gen (DyadRoot.eval ζ) ≤ F :=
  mem_subfield.trans gen_le.symm

lemma site_event (P : Site) : ∀ᶠ F in atTop, P.Over F :=
  (eventually_ge_atTop _).mono fun _ h => site_over.mpr h

lemma root_event (ζ : DyadRoot) : ∀ᶠ F in atTop, DyadRoot.Over ζ F :=
  (eventually_ge_atTop _).mono fun _ h => root_over.mpr h

lemma incl_xy (h : P.Over F) (le : F ≤ E) : pairMap (incl le) (xy F P) = xy E P := by
  apply Prod.ext <;> apply E.emb.injective <;>
    rw [show pairMap (incl le) (xy F P) =
      (incl le (xy F P).1, incl le (xy F P).2) from rfl] <;>
    simp [xy, h.emb_num', (h.mono le).emb_num']

lemma incl_unitAt (h : DyadRoot.Over ζ F) (le : F ≤ E) :
    incl le (unitAt F ζ) = unitAt E ζ := by
  have he := root_over.mpr ((root_over.mp h).trans le)
  exact E.emb.injective (by simp [unitAt, h.emb_eval', he.emb_eval'])

lemma xy_dyad (F) (ζ) : xy F (.ofDyad ζ) = (1, unitAt F ζ) := by simp [xy, unitAt]
lemma unitAt_one (F) : unitAt F 1 = 1 := by simp [unitAt]
lemma xy_id (F) : xy F idSite = (1, 1) := (xy_dyad F 1).trans (by rw [unitAt_one])
lemma xy_origin (F) : xy F .origin = (1, 0) := rfl
lemma xy_inf (F) : xy F .infinity = (0, 1) := rfl


lemma det_xy (F) (P Q) : detB (xy F P) (xy F Q) = P.det' F Q := by
  simp [detB, xy, Site.det', mul_comm]

lemma sep_xy (h : P.Over F) (k : Q.Over F) (hne : P ≠ Q) :
    IsUnit (detB (xy F P) (xy F Q)) := by
  simpa [isUnit_iff_ne_zero, det_xy, h.det'_eq_zero k]

lemma irr_eq_top {R : Type} [CommRing R] {p : R × R} :
    irr p = ⊤ ↔ IsCoprime p.1 p.2 := by
  rw [irr, Ideal.span_insert, Ideal.sup_eq_top_iff_isCoprime]

open _root_.NumberField

lemma irr_xy (h : P.Over F) : irr (xy F P) = ⊤ :=
  irr_eq_top.mpr (h.isCoprime.symm.map (algebraMap (𝓞 F) F))

lemma paid_xy (h : P.Over F) {a b t : ℝ} (ht : 0 ≤ t) :
    Paid (linM s a b (xy F P) t) (archFee (t * (P.height + 1))) := by
  apply paid_lin_arch ht
  rintro (v | v)
  · rw [archFee, Real.exp_zero]
    exact ⟨v.abv_int_le_one _, v.abv_int_le_one _⟩
  · exact (max_le_iff.mp (h.infinite v).le).symm

lemma paid_unit (h : DyadRoot.Over ζ F) {a : ℝ} :
    Paid (rotM s a (unitAt F ζ)) 0 := paid_rot (fun v => h.abv_eval' v.abv)


lemma unit_mul (h : DyadRoot.Over ζ F) (k : DyadRoot.Over η F)
    (l : DyadRoot.Over (ζ * η) F) :
    unitAt F (ζ * η) = unitAt F ζ * unitAt F η :=
  F.emb.injective (by simp [unitAt, h.emb_eval', k.emb_eval', l.emb_eval'])

lemma det_rotate (h : DyadRoot.Over ζ F) (k : P.Over F) (l : (P.rotate ζ).Over F) :
    detB (xy F P) (unitAt F ζ * (xy F (P.rotate ζ)).1, (xy F (P.rotate ζ)).2) = 0 := by
  apply F.emb.injective
  simp [detB, xy, unitAt, h.emb_eval', k.emb_num', l.emb_num']
  cases P <;> simp [Site.rotate, Site.den, Site.num]
  ring


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SampleInjective
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Batch
public import OAI.NumberTheory.Langlands.ED.Code.StarAction

/-!
# Entering scanner outputs in stripes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]

/-- Pencil matching the sample ratios. -/
structure Gear (b : Bundle n X) where
  T : Target G
  A : Diagram n G
  e : IsoA X (A 0)
  stars : PencilStars T A
  short {Y Z U : G} {f : Mor Y Z} {g : Mor Z U} (h : T.short f g) :
    f.Monic ∧ g.Epic ∧ f.range = g.ker
  scalar (c) : T.scalar c (A 0) = Space.scalar (A 0) c
  matches' {p} (hp : p ≠ 0) : Matches A e (vp p) (b.F p)
  valid : b.Valid

/-- Column lengths separate nested cuts. -/
def Sharp (G : Ac.{0}) [Abel G] : Prop :=
  ∀ {X : G} {U V : Sb X}, U ≤ V → (∀ ℓ : Length G ℝ, ℓ.sb U = ℓ.sb V) → U = V

variable {I J : Type} [Fintype I] [Fintype J]

structure Enters (b : Bundle n X) (q : I → Query n J) (p : n → ℤ)
    (s : Stripe I n) (S : Panel J) (r : I × J → n → P) : Prop where
  ne : p ≠ 0
  probe (i) : (q i).p = p
  pts (i) : (q i).pt = S.pt
  loc (i j) : along p (q i).a (S.pt j) = r (i,j)
  row : s.row = vp p
  degree (i) : (q i).actual b.T = s.d
  twist (i) : b.twistAt (q i) = s.u i
  panel : S.OK
  stripe : s.Good S

variable {b : Bundle n X} (z : Gear b)

omit [Abel G] [Space G] [Fintype I] in
lemma Enters.good {q : I → Query n J} {p} {s : Stripe I n} {S r}
    (h : Enters b q p s S r) (i) : (q i).Good b.T :=
  ⟨h.probe i ▸ h.ne, h.pts i ▸ h.panel.distinct, h.degree i ▸ h.stripe.1,
    h.degree i ▸ h.stripe.2⟩

/-- Standard comparison iso. -/
def adapter (I : Type) [Fintype I] (X : G) : IsoA (copies I X) (CopiesOn X I) :=
  (Pack.biproPack X I).iso (Col.copies _ X) (IsoA.refl X)

namespace Gear

def leg (a : n → P) : IsoA (z.A 0) X :=
  z.e.symm.trans (z.valid.v_iso a).iso

/-- Gauge and place into columns. -/
def sleeve (r : I → n → P) :
    IsoA (copies I (z.A 0)) (CopiesOn X I) :=
  (bipro.iso fun i => z.leg (r i)).trans (adapter _ _)

lemma sleeve_proj (r : I → n → P) (i) :
    (z.sleeve r).hom ≫ₐ (Col.copies I X).proj i =
      bipro.proj _ i ≫ₐ z.e.inv ≫ₐ b.V (r i) := by
  have a : (adapter I X).hom ≫ₐ (Col.copies I X).proj i = bipro.proj _ i :=
    ((Pack.biproPack X I).map_proj _ (aid _) i).trans (Mor.seq_aid _)
  rw [sleeve,IsoA.trans_hom,Mor.seq_assoc,a,bipro.iso_hom,bipro.map_proj]
  rfl
variable {q : I → Query n J} {p} {s : Stripe I n} {S r}
    (h : Enters b q p s S r)

include h

omit [Fintype I] in
lemma rowMatch : Matches z.A z.e s.row (b.F p) := h.row ▸ z.matches' h.ne

lemma shortStripe :
    (s.inc S z.A).Monic ∧ ((s.comp S).test S z.A).Epic ∧
    (s.inc S z.A).range = ((s.comp S).test S z.A).ker :=
  z.short (z.stars.short h.panel h.stripe)

lemma inLength (ℓ : Length G ℝ) :
    ℓ (s.inObj z.A) = Fintype.card I * ((s.d.toNat:ℝ) * ℓ X) := by
  obtain ⟨j⟩ := z.stars.shift (W := -s.width) (V := 0)
    (z.rowMatch h).denominators (1/s.d) (by rw [zero_sub, neg_neg]; rfl)
  rw [Stripe.inObj, copies, Length.apply_bipro]
  simp [ℓ.iso (j.trans z.e.symm), Stripe.Coord, mul_assoc]

end Gear

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

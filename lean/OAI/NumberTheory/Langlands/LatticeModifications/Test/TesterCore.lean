module

public import OAI.NumberTheory.Langlands.LatticeModifications.TesterTest
public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import OAI.NumberTheory.Langlands.DG.Scope

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
# Stable tester

The dg category of tests is the enhanced Verdier quotient of bounded
complexes of packets by the relations. We carry the predicate `null`,
the thick hull of the relations; e.g. on a full subcategory of packets
we can use the restriction of `null` (not just the restriction of `rel`).

Also some key properties used in applications (resolution, rank,
Hom concentration).

Paper 4, comparison-models.
-/

namespace Test

variable {ι : Type} (S : Test ι)

/-- Stable tester. -/
def T : DGCat.{0} := S.Tw.quot S.rel

instance : Stable S.T := inferInstanceAs (Stable (S.Tw.quot S.rel))

/-- Canonical enhanced functor. -/
def q : Enh S.Tw S.T := S.Tw.quotient S.rel

/-- The generator functor. -/
@[instance_reducible]
def gen : S.Packet ⥤ S.T.Obj := cpx.ι S.Packet ⋙ S.q.h

instance : S.gen.Additive := by unfold gen; infer_instance

/-- Its enhancement. -/
@[instance_reducible]
def embed : Enh (lin S.Packet) S.T := S.q.comp (tw.ι (lin S.Packet)).enh

/-- Class of null complexes. -/
def null : S.Tw.Obj → Prop := S.Tw.triCat.thick S.rel

theorem thick_null : S.Tw.triCat.Thick S.null := S.Tw.triCat.thick_isThick _

theorem null_of_rel {X} : S.rel X → S.null X := S.Tw.triCat.le_thick _ _

theorem verdier [RoofLaw] : IsVerdier S.null S.q := S.Tw.quotient_verdier_thick _

theorem null_iff [RoofLaw] {X} : S.null X ↔ IsZero (S.q.ob X) :=
  (S.verdier.isZero_iff (X := X)).symm

variable (p : S.Packet → Prop)

/-- Restricted to a full packet domain. -/
@[instance_reducible]
def qOn : Enh (cpx (FullDom p)) S.T := S.q.comp (cpx.map (FullDom.inc p)).enh

def nullOn (X : (cpx (FullDom p)).Obj) : Prop := S.null ((cpx.map (FullDom.inc p)).obj X)

@[instance_reducible]
def embedOn : Enh (lin (FullDom p)) S.T :=
  (S.qOn p).comp (tw.ι (lin (FullDom p))).enh

theorem nullOn_iff [RoofLaw] {X} : S.nullOn p X ↔ IsZero ((S.qOn p).ob X) :=
  S.null_iff

/-- Every complex can be resolved into this packet domain. -/
def ResolvesOn : Prop :=
  ∀ X : S.Tw.Obj, ∃ (Y : S.Tw.Obj) (_ : cpx.Cover Y p) (f : X ⟶ Y),
    IsIso (S.q.h.map f)

/-- Resolutions with cells in any tail. -/
def Resolves : Prop :=
  ∀ p, S.Tail p → S.ResolvesOn p

/-- Rank realization and splitting. -/
structure Ranked : Prop where
  rank_nonneg (a) : 0 ≤ S.rank a
  realize (x : ι → ℚ) (r : ℝ) (hr : 0 ≤ r) : ∃ a, S.label a = x ∧ S.rank a = r
  zero {a} : S.rank a = 0 → IsZero (S.gen.obj a)
  split {a b c} : S.label a = S.label b → S.label a = S.label c →
    S.rank a = S.rank b + S.rank c → Nonempty (S.gen.obj a ≅ (S.gen.obj b ⊞ S.gen.obj c))

/-- Concentration of Hom for positive label differences. -/
def Concentrated : Prop :=
  ∀ a b, S.cone.Pos (Lab.qr (S.label b) - Lab.qr (S.label a)) →
    ∀ n, n ≠ 0 → Subsingleton (S.gen.obj a ⟶ S.T.triCat.shift (S.gen.obj b) n)

/-- Basic goodness package. -/
structure Good : Prop extends S.Ranked where
  resolves : S.Resolves
  concentrated : S.Concentrated

theorem embed_ob (a : S.Packet) : S.embed.ob a = S.gen.obj a := rfl

theorem embed_h : lin.ι _ ⋙ S.embed.h = S.gen := by
  rw [embed,DGCat.Obj.comp_h,Strict.enh_h]
  rfl

theorem embedOn_eq : S.embedOn p = S.embed.comp (lin.map (FullDom.inc p)).enh := by
  unfold embedOn qOn embed
  rw [DGCat.Obj.comp_assoc,DGCat.Obj.comp_assoc,
    ← Strict.comp_enh, ← Strict.comp_enh]
  rfl

theorem embedOn_ob (a : FullDom p) :
    (S.embedOn p).ob a = S.gen.obj a.val := rfl

theorem embedOn_h : lin.ι _ ⋙ (S.embedOn p).h = FullDom.inc p ⋙ S.gen := by
  rw [embedOn_eq,DGCat.Obj.comp_h,Strict.enh_h,← embed_h]
  rfl

end Test
end OAI.NumberTheory.Langlands.LatticeModifications

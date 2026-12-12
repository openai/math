module

public import OAI.NumberTheory.Transcendence.Deep.Artin.Arch
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-!
# Étale to Betti comparison map

Via the complex-points-to-étale geometric morphism, yielding
a strict comparison of Godement complexes, followed by the
singular–Godement comparison in the latter-to-former direction.

* `Arch.relCompare`: strict comparison (relative to a fixed complex
  point of a base scheme). `Arch.cmp`: as natural transformation.
* `Arch.EB`: on cohomology (to singular).
* `Cell.EB`: also for cells.

Totalizations: zero if the analytification input `EtaleAnFacts`
is unavailable; and zero if the leg of the singular–Godement
zigzag from singular is not bijective on cohomology in this degree.

Also states the Artin comparison target for constant torsion
coefficients ℤ/n (n nonzero).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {X Y S T : Scheme.{0}} {K : Type*} [Ring K]

namespace Arch

open Opposite

/-- `Arch.rel` as a map of diagrams. -/
def relSites [EtaleAnFacts] (s : S.pt ℂ) :
    (topSites.pre (SFT.anFunctor s)).Map (etSites.pre (SFT.forget S)) where
  app U := rel U.π s
  naturality f := rel_naturality f.hom _ (fun _ => rfl)

variable (π : X ⟶ S) (ρ : Y ⟶ T) (s : S.pt ℂ) (t : T.pt ℂ)
    (A : Type) [AddCommGroup A]

abbrev anConst : CxSh (TopSite (π.An s)) :=
  CxSh.const _ (Cx.single 0 A)

open Classical in
def relCompare : Et.cochain A X ⟶ₖ (anConst π s A).Rsections :=
  if _ : EtaleAnFacts then
    (CxSh.Arrow.const (rel π s) (.id _)).rg
  else 0

theorem relCompare_eq [h : EtaleAnFacts] :
    relCompare π s A = (CxSh.Arrow.const (rel π s) (.id _)).rg := by
  rw [relCompare, dite_eq_left h]

theorem relCompare_unit [EtaleAnFacts] :
    (relCompare π s A).comp (Et.augMap X A) =
      Betti.coeffUnit (TopSite (π.An s)) (Cx.single 0 A) := by
  rw [relCompare_eq]
  exact (Betti.coeffUnit_nat (rel π s) (.id (Cx.single 0 A))).trans (Cx.Hom.comp_id _)

theorem relCompare_pull (g : X ⟶ Y) (c : C(π.An s, ρ.An t))
    (h : ∀ x, g.pt x.val = (c x).val) :
    (relCompare π s A).comp (Et.pull A g) =
      ((Betti.sheafTheory A).map (TopCat.ofHom c).op).comp (relCompare ρ t A) := by
  by_cases e : EtaleAnFacts
  · rw [relCompare_eq, Et.pull, ← CxSh.Arrow.rg_comp, relCompare_eq]
    have k := congrArg (fun f => (CxSh.Arrow.const f (.id (Cx.single 0 A))).rg)
      (rel_naturality g c h)
    exact k.trans (CxSh.Arrow.rg_comp (CxSh.Arrow.const (TopSite.map c) (.id _))
      (CxSh.Arrow.const (rel ρ t) (.id _)))
  rw [relCompare, dite_eq_right e, relCompare, dite_eq_right e, Cx.Hom.zero_comp, Cx.Hom.comp_zero]

variable (K) in
lemma relCompare_linear [Module K A] : (relCompare π s A).Linear K := by
  unfold relCompare
  split
  · exact CxSh.Arrow.Linear.rg (fun _ _ _ _ => rfl)
  exact Cx.Hom.linear_zero

def EB (i : ℤ) : Et.cohom A X i →+ Betti.cohom A (π.An s) i :=
  (Betti.shBet A (π.An s) i).comp ((relCompare π s A).H i)

theorem EB_apply (i : ℤ) (x) :
    EB π s A i x = Betti.shBet A _ i ((relCompare π s A).H i x) := rfl

/-- Relative Godement comparison as natural transformation. -/
def cmp : Cx.NatX (Et.via (SFT.forget S) A)
    (((topSites.pre (SFT.anFunctor s)).constants A).Rsections) where
  app U := relCompare U.unop.π s A
  naturality f := (relCompare_pull _ _ s s A f.unop.hom ((SFT.anFunctor s).map f.unop).hom
    (fun _ => rfl)).symm

lemma cmp_app (U : (SFT S)ᵒᵖ) : (cmp s A).app U = relCompare U.unop.π s A := rfl

variable (K) in
lemma cmp_linear [Module K A] : (cmp s A).Linear K :=
  fun U => relCompare_linear K U.unop.π s A

theorem cmp_eq [EtaleAnFacts] :
    cmp s A = (Coeffs.Arrow.const (relSites s) (.id (Cx.single 0 A))).rg :=
  Cx.NatX.ext fun U => relCompare_eq U.unop.π s A

variable {A}

theorem relCompare_post {B : Type} [AddCommGroup B] (a : A →+ B) :
    (relCompare π s B).comp (Et.post X a) =
      ((Betti.theoryPost a).app (op (TopCat.of (π.An s)))).comp (relCompare π s A) := by
  by_cases e : EtaleAnFacts
  · rw [relCompare_eq, relCompare_eq, Et.post, Betti.theoryPost, Coeffs.Hom.rg_app]
    erw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp]
    exact congrArg (fun f => (CxSh.Arrow.const f (Cx.single.map 0 a)).rg)
      ((Geom.id_comp (rel π s)).trans (Geom.comp_id _).symm)
  rw [relCompare, dite_eq_right e, relCompare, dite_eq_right e, Cx.Hom.zero_comp, Cx.Hom.comp_zero]

theorem cmp_post {B : Type} [AddCommGroup B] (a : A →+ B) :
    (cmp s B).comp (Et.viaPost (SFT.forget S) a) =
      (Coeffs.Hom.const (topSites.pre (SFT.anFunctor s)) (Cx.single.map 0 a)).rg.comp
        (cmp s A) :=
  Cx.NatX.ext fun U => relCompare_post U.unop.π s a

end Arch

namespace Cell

variable (C : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] (i : ℤ)

def EB : C.Het A i →+ C.HB s A i :=
  (C.shBet (SFT.anFunctor s) A i).comp ((C.cohNat (Arch.cmp s A)).H i)

theorem EB_apply (x) :
    C.EB s A i x =
      C.shBet (SFT.anFunctor s) A i ((C.cohNat (Arch.cmp s A)).H i x) := rfl

theorem EB_apply' [EtaleAnFacts] (x) :
    C.EB s A i x =
      C.shBet (SFT.anFunctor s) A i ((Arch.relSites s).restrict C A i x) := by
  rw [EB_apply, Arch.cmp_eq]
  rfl

theorem EB_smul [Module K A] (r : K) (x) :
    C.EB s A i (r • x) = r • C.EB s A i x := by
  rw [EB_apply, EB_apply, (cohNat_linear (Arch.cmp_linear K s A)).H_smul, shBet_smul]

end Cell

/-- Artin comparison target. -/
class ArtinComparison : Prop where
  qiso {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ)
    (n : ℕ) [NeZero n] :
    (Arch.relCompare X.π s (ZMod n)).Qiso

attribute [irreducible] Cell.EB Arch.EB

end OAI.NumberTheory.Transcendence

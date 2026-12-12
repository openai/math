module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberExactness
public import OAI.NumberTheory.Transcendence.Deep.Et.Finite
import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Exactness at algebraically closed fibers

Étale cohomology comparisons are invariant under extension between
algebraically closed geometric fibers in characteristic zero. The lifting
and vanishing test therefore depends only on the center of the fiber.
-/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Limits AlgebraicGeometry Cell Site

attribute [local irreducible] Et.pull Et.post CxSh.sectionCx CxSh.god

variable {m : ℕ} [NeZero m] {i : ℤ} [EtFinite]

lemma bijective_pullHet_of_algClosedExtension {K L : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [IsAlgClosed L]
    {B : Cell (SchFT K)} {C : Cell (SchFT L)} {u : Sp L ⟶ Sp K}
    {f : Along C B u} (hf : f.IsCart) :
    Function.Bijective (f.pullHet (ZMod m) i) := by
  suffices h : (f.pullCet (ZMod m)).Qiso from h i
  refine (hf.qiso_pull_iff (Et.bc u (ZMod m))).mpr (B.qiso_cohNat fun j => ?_)
  exact EtFinite.invariance ((B.X j).cart u).pb m

attribute [local irreducible] Along.pullHet

variable {S : Scheme.{0}} {A : Cell (SFT S)} {x y : S.GeomPt}

lemma FiberExactness.of_algClosedFieldExtension (p : S ⟶ Sp ℚ)
    (k : Sp y.Ω ⟶ Sp x.Ω) (e : k ≫ x.hom = y.hom) :
    FiberExactness A m i x ↔ FiberExactness A m i y := by
  let := (Sp.pre (x.hom ≫ p)).toAlgebra
  have : CharZero x.Ω := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let r := Gen.ofField k e
  have hr := Gen.ofField_isIso k e
  let g := (A.isCart_bc _).lift (A.bc _) k e
  let f := g.pullHet (ZMod m) i
  have hf : Function.Bijective f :=
    bijective_pullHet_of_algClosedExtension ((A.isCart_bc _).isCart_lift (A.isCart_bc _) k e)
  have kernel a : (A.bc x.hom).pullHet (ZMod m) i a = 0 ↔
      (A.bc y.hom).pullHet (ZMod m) i a = 0 := by
    rw [← hf.injective.eq_iff, map_zero]
    simp only [f,g,pullHet_lift_apply]
  have compat (V : S.EtChart) (t : x.Lift V.hom) a :
      f (chartHet V a x t) = chartHet V a y (r.on t) := by
    let c := A.isCart_bc V.hom
    let u := c.lift (A.bc _) _ t.fac
    have w := (Gen.ofField_on k e t).symm
    have eq : g.comp' u _ w = c.lift (A.bc _) _ (r.on t).fac :=
      c.hom_ext (by simp [g,u]; exact (c.lift_base ..).symm)
    change g.pullHet (ZMod m) i (u.pullHet _ _ _) = _
    rw [← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ w, eq]
    rfl
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨b,rfl⟩ := hf.surjective a
      obtain ⟨V,t,c,rfl⟩ := h.lift b
      exact ⟨V,r.on t,c,(compat ..).symm⟩
    · intro a ha
      obtain ⟨V,t,h0⟩ := h.kill a ((kernel a).mpr ha)
      exact ⟨V,r.on t,h0⟩
  · intro h
    constructor
    · intro b
      obtain ⟨V,s,c,hc⟩ := h.lift (f b)
      obtain ⟨t,rfl⟩ := (hr V).surjective s
      exact ⟨V,t,c,hf.injective ((compat ..).trans hc)⟩
    · intro a ha
      obtain ⟨V,s,h0⟩ := h.kill a ((kernel a).mp ha)
      exact ⟨V,hr.inv.on s,h0⟩

/-- Pointwise exactness is shared by geometric points over the same center. -/
public theorem FiberExactness.of_geometricPoint (p : S ⟶ Sp ℚ) (h : FiberExactness A m i x)
    (e : x.center = y.center) : FiberExactness A m i y := by
  obtain ⟨u,-⟩ : (default : Sp x.Ω) ∈ Set.range (pullback.fst x.hom y.hom) := by
    rw [Scheme.Pullback.range_fst]; exact ⟨default,e.symm⟩
  let j := (OverPoint.ofPoint u).hom
  let z := Scheme.GeomPt.of (j ≫ pullback.fst _ _ ≫ x.hom)
  have hz : FiberExactness A m i z := (FiberExactness.of_algClosedFieldExtension p (j ≫ pullback.fst _ _) (Category.assoc ..)).mp h
  apply (FiberExactness.of_algClosedFieldExtension (y := z) p (j ≫ pullback.snd _ _) _).mpr hz
  rw [Category.assoc, ← pullback.condition]

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

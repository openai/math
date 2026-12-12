module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap

/-!
# Weight compatibilities

Weights respect pullback, including along base change.
Shift gives exact identification. Weights base change along
extensions of coefficient fields.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry


namespace OAI.NumberTheory.Transcendence

open Deligne

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg Cell.coh Cell.cohNat Cell.betSh

attribute [local irreducible] Geo.weightTest
attribute [local implicit_reducible] SFT.baseChangeFunctor

namespace Cell
open Geo

variable {K L : Type} [Field K] [Field L] {X Y : Cell (SchFT K)}
    {s : K →+* ℂ} {t : L →+* ℂ} {i w : ℤ}

section
variable [ZigComparison] {R : Type} [Ring R]

lemma mem_W_iff_of_zig {x : X.HB (Sp.pt s) R i} {z} (h : Zig x z) :
    x ∈ X.W s R i w ↔ z ∈ (weightTest s R).onCoh X i w := by
  rw [mem_W_iff, ((ZigComparison.zigs X _ R i).betSh_eq x z).mpr h]

lemma pullB_mem_W (f : X ⟶ Y) {y} (hy : y ∈ Y.W s R i w) :
    pullB (Sp.pt s) R i f y ∈ X.W s R i w :=
  (mem_W_iff_of_zig (((ZigComparison.zigs Y (Sp.pt s) R i).zig_betSh y).pull f)).mpr
    ((weightTest s R).pull_mem f ((Y.mem_W_iff ..).mp hy))


lemma Along.pullB_mem_W {Z : Cell (SchFT L)} {σ : K →+* L}
    (f : Along Z X (Sp.map σ)) (h : (Sp.map σ).pt (Sp.pt t) = Sp.pt s)
    {x} (hx : x ∈ X.W s R i w) :
    f.pullB R i h x ∈ Z.W t R i w :=
  (mem_W_iff_of_zig (((ZigComparison.zigs X _ R i).zig_betSh x).along f (SFT.anBC _ h))).mpr
    ((weightTest_maps_over s σ (topSites.preMap (SFT.anBC _ h))).along f
      ((X.mem_W_iff ..).mp hx))

lemma natS_mem_W {r : K →+* ℂ}
    (a : SFT.anFunctor (Sp.pt r) ⟶ SFT.anFunctor (Sp.pt s))
    {x} (hx : x ∈ X.W s R i w) :
    X.natS R i a x ∈ X.W r R i w := by
  refine (mem_W_iff_of_zig (((ZigComparison.zigs X _ R i).zig_betSh x).nat a)).mpr ?_
  rw [Sites.Map.restrict_eq]
  exact (weightTest_maps ..).onCoh ((X.mem_W_iff ..).mp hx)


lemma postS_mem_W {R' : Type} [Ring R'] (a : R →+ R') {x} (hx : x ∈ X.W s R i w) :
    X.postS (SFT.anFunctor (Sp.pt s)) i a x ∈ X.W s R' i w :=
  (mem_W_iff_of_zig (((ZigComparison.zigs X _ R i).zig_betSh x).post a)).mpr
    ((weightTest_maps ..).onCoh ((X.mem_W_iff ..).mp hx))

lemma shiftB_mem_W_iff {d j : ℤ} (h : d+j=i) (x) :
    X.shiftB (Sp.pt s) R h x ∈ X.W s R j w ↔ x ∈ (X.shift d).W s R i w :=
  (mem_W_iff_of_zig ((zig_shift_iff _ R h x _).mp
    ((ZigComparison.zigs (X.shift d) _ R i).zig_betSh x))).trans
      (((weightTest s R).shift_mem_iff h _).trans ((X.shift d).mem_W_iff ..).symm)

lemma shiftB_symm_mem_W_iff {d j : ℤ} (h : d+j=i) (x) :
    (X.shiftB (Sp.pt s) R h).symm x ∈ (X.shift d).W s R i w ↔ x ∈ X.W s R j w := by
  rw [← shiftB_mem_W_iff h, LinearEquiv.apply_symm_apply]

lemma δB_mem_W {j : ℤ} (f : X ⟶ Y) (h : i+1=j) {x} (hx : x ∈ X.W s R i w) :
    δB (Sp.pt s) R f h x ∈ (cone f).W s R j w :=
  Submodule.neg_mem _ (pullB_mem_W (πCone f)
    ((shiftB_symm_mem_W_iff ((add_comm ..).trans h) x).mpr hx))

end

/-! ### Extension of coefficients -/

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

lemma castB_mem_W [ZigComparison] {x} (hx : x ∈ X.W s R i w) :
    X.castB (Sp.pt s) i R S x ∈ X.W s S i w :=
  postS_mem_W _ hx

lemma extract_castB [HBFinite] {T : Scheme} (A : Cell (SFT T)) (s : T.pt ℂ) (i : ℤ)
    [IsNoetherianRing R] [Module.Flat R S] (l : S →ₗ[R] R) :
    (A.isBaseChange_castB s i R S).isBC.extract l =
      A.postS (SFT.anFunctor s) i l.toAddMonoidHom := by
  ext y
  induction y using (A.isBaseChange_castB s i R S).isBC.induction with
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | smul a x =>
    rw [IsBC.extract_smul_apply, castB_apply,
      ← postS_smulMap, ← postS_smulMap, ← postS_comp_apply, ← postS_comp_apply]
    congr 2
    ext r
    change l a * r = l (a * algebraMap R S r)
    rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]


variable [ZigComparison] [HBFinite] [IsNoetherianRing R] [Module.Free R S]
    (X s i w) (R S)

lemma span_castB_W :
    Submodule.span S (X.castB (Sp.pt s) i R S '' X.W s R i w) = X.W s S i w := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact castB_mem_W hx
  intro y hy
  let h := (X.isBaseChange_castB (Sp.pt s) i R S).isBC
  apply (IsBC.mem_spanMap_iff (f := h.linearMap) h (p := X.W s R i w)).mpr
  intro l
  change h.extract l y ∈ _
  rw [extract_castB]
  exact postS_mem_W _ hy

end


lemma castB_mem_W_iff [ZigComparison] {R S : Type} [Field R] [CommRing S]
    [Algebra R S] [Nontrivial S] (x) :
    X.castB (Sp.pt s) i R S x ∈ X.W s S i w ↔ x ∈ X.W s R i w := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap R S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap R S).injective)
  have e : g.toAddMonoidHom.comp (algebraMap R S).toAddMonoidHom = AddMonoidHom.id _ :=
    congrArg LinearMap.toAddMonoidHom hg
  refine ⟨fun hx => ?_, castB_mem_W⟩
  have h := postS_mem_W g.toAddMonoidHom hx
  rw [castB_apply, ← postS_comp_apply, e, postS_id] at h
  exact h

end Cell

end OAI.NumberTheory.Transcendence

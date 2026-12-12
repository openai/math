module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageCapture
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageShift
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Projectivity argument for proper integral locally factorial groups

We prove `projective_of_factorial`, via the following method:

* For a proper integral commutative group variety G over k, let
  L=k(G), finite over a rational function field F=k(t). Choose
  nonempty affine open U of G.
* A separator emits a value in R(t) at x∈G(R) for any local ring R.
  Here R(t) means Gauss localization. Our separators: evaluate the
  coordinates of U at x+y for y the generic point; this takes place
  in R(t)⊗_F L. Expand in fixed basis. Joint separation obvious
  from cancellation.
* Why does x+y land in U? If x supported at closed point, then
  any maximal ideal of R(t)⊗_F L (finite over local R(t)) lies
  over the maximal ideal of R, so there x has closed support
  and y generic; their sum has generic support (`Shift`).
  General x then follows by specializing from a closed-support
  case (the stalk-point at a closed specialization).
* The projectivity criterion of `Capture` applies, given locally
  factorial G. Idea: the reduced-fraction coefficients in t of
  each separator give a projective-space-valued map. Indeed over
  a factorial stalk R we have reduced fractions consistent with
  the generic one and specializing to valid (possibly non-reduced)
  presentations. Thus maps extend and still separate.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Coverage

variable {k : Type} [Field k]
variable {F L : Type} [Field F] [Field L] [Algebra k F] [Algebra F L]
variable {σ ι : Type}

structure Weft (G : AGp (Sp k)) [IrreducibleSpace G.alg.X]
    (F L σ ι : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] where
  j : F →+* Gauss σ k
  j_eq (a : k) : j (algebraMap k F a) = Gauss.const σ k a
  b : Module.Basis ι F L
  y : G.alg.X.pt L
  over : (G.alg.π.pt y).toRingHom = (algebraMap F L).comp (algebraMap k F)
  generic : y.support = genericPoint _
  chart : AChart G.alg.π
  mem : genericPoint G.alg.X ∈ chart.U

namespace Weft

variable {G : AGp (Sp k)} [IrreducibleSpace G.alg.X]
    (W : Weft G F L σ ι)
variable {R S B : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [CommRing B]

def base (s : (Sp k).pt R) : F →+* Gauss σ R :=
  (Gauss.map σ s.toRingHom).comp W.j

lemma map_base (s : (Sp k).pt R) (f : R →+* S) :
    (Gauss.map σ f).comp (W.base s) = W.base (s.map f) := by
  simp [base, Gauss.map_comp, RingHom.comp_assoc]

/-- Compatible pair of maps from R(t) and L. -/
def Compatible (s : (Sp k).pt R) (a : Gauss σ R →+* B) (l : L →+* B) : Prop :=
  a.comp (W.base s) = l.comp (algebraMap F L)

variable {W} {s : (Sp k).pt R} {a : Gauss σ R →+* B} {l : L →+* B}

lemma Compatible.basePt (h : W.Compatible s a l) :
    s.map (a.comp (Gauss.const σ R)) = G.alg.π.pt (W.y.map l) := by
  rw [← Sp.pt_toRingHom (s.map _), ← Sp.pt_toRingHom (G.alg.π.pt _)]
  congr 1
  rw [Scheme.pt.pt_map, Sp.toRingHom_map, Sp.toRingHom_map, W.over]
  ext r
  have := RingHom.congr_fun h (algebraMap k F r)
  simpa [base, W.j_eq, Gauss.map_const] using this

def Compatible.sum (h : W.Compatible s a l) (x : G.pt s) :
    G.pt (s.map (a.comp (Gauss.const σ R))) :=
  G.map _ rfl x + G.mkPt (W.y.map l) h.basePt.symm

variable (W) [Fintype ι]

/-- The coefficients of the coordinate readings at translated points. -/
def Expansion (x : G.pt s) (v : W.chart.I → ι → Gauss σ R) : Prop :=
  ∀ (B : Type) [CommRing B] (a : Gauss σ R →+* B) (l : L →+* B), W.Compatible s a l →
    ∀ {t : (Sp k).pt B} (x' y' : G.pt t),
    x'.val = x.val.map (a.comp (Gauss.const σ R)) → y'.val = W.y.map l →
    (∀ z, (x' + y').val.hom z ∈ W.chart.U) ∧
    ∀ i, (x' + y').val.Reads (W.chart.z i) (∑ j, a (v i j) * l (W.b j))

variable {W}

lemma Expansion.map {x : G.pt s} {v : W.chart.I → ι → Gauss σ R}
    (h : W.Expansion x v) (f : R →+* S) {s' : (Sp k).pt S} (hf : s.map f = s') :
    W.Expansion (G.map f hf x) (fun i j => Gauss.map σ f (v i j)) := by
  subst s'
  intro B _ a l ha t x' y' ex ey
  suffices x'.val =
      x.val.map ((a.comp (Gauss.map σ f)).comp (Gauss.const σ R)) by
    exact h _ (a.comp (Gauss.map σ f)) l (by
      rw [Compatible, RingHom.comp_assoc, map_base]; exact ha) x' y' this ey
  rw [ex, val_map, Scheme.pt.map_map]
  congr 1
  ext z
  simp [Gauss.map_const]

/-- Tensor product properties used. -/
structure Central (W : Weft G F L σ ι) (s : (Sp k).pt R)
    (a : Gauss σ R →+* B) (l : L →+* B) : Prop where
  compatible : W.Compatible s a l
  unique : Function.Bijective (fun v : ι → Gauss σ R => ∑ j, a (v j) * l (W.b j))
  finite : a.Finite
  inj : Function.Injective a
  desc {C : Type} [CommRing C] (a' : Gauss σ R →+* C) (l' : L →+* C)
    (h : W.Compatible s a' l') :
    ∃ f : B →+* C, f.comp a = a' ∧ f.comp l = l'

open Algebra.TensorProduct TensorProduct in
lemma exists_central (W : Weft G F L σ ι) (s : (Sp k).pt R) :
    ∃ (B : Type) (_ : CommRing B) (a : Gauss σ R →+* B) (l : L →+* B),
      W.Central s a l := by
  let := (W.base s).toAlgebra
  let a := includeLeft (R := F) (S := F) (A := Gauss σ R) (B := L)
  let l := includeRight (R := F) (A := Gauss σ R) (B := L)
  refine ⟨_, inferInstance, a.toRingHom, l.toRingHom, ?_, ?_, ?_, ?_, ?_⟩
  · exact RingHom.ext fun z => (a.commutes z).trans (l.commutes z).symm
  · convert (W.b.baseChange (Gauss σ R)).equivFun.symm.bijective using 1
    funext v
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.Basis.baseChange_apply, Algebra.smul_def]
    rfl
  · have := Module.Finite.of_basis W.b
    change (algebraMap (Gauss σ R) (Gauss σ R ⊗[F] L)).Finite
    rw [RingHom.finite_algebraMap]
    infer_instance
  · exact includeLeft_injective (S := F) (algebraMap F L).injective
  · intro C _ a' l' h
    let := (a'.comp (W.base s)).toAlgebra
    let p : Gauss σ R →ₐ[F] C := ⟨a', fun _ => rfl⟩
    let q : L →ₐ[F] C := ⟨l', fun z => (RingHom.congr_fun h z).symm⟩
    let g := Algebra.TensorProduct.lift p q (fun _ _ => Commute.all ..)
    refine ⟨g.toRingHom, RingHom.ext fun z => ?_, RingHom.ext fun z => ?_⟩
    · change g (z ⊗ₜ[F] 1) = p z
      simp [g]
    · change g (1 ⊗ₜ[F] z) = q z
      simp [g]

open IsLocalRing

omit [Fintype ι] in
lemma images_add {t : (Sp k).pt B} (x y : G.pt t) (z : Sp B)
    (hx : IsClosed {x.val.hom z}) (hy : y.val.hom z = genericPoint _) :
    (x + y).val.hom z = genericPoint _ := by
  let f := ((Sp B).ptRes z).toRingHom
  have h (p : G.pt t) : (G.map f rfl p).val.support = p.val.hom z := by
    rw [val_map, ← Scheme.pt.pt_hom, Scheme.pt.support_pt, Sp.pt_toRingHom,
      Scheme.pt.support_ptRes]
  rw [← h, map_add]
  exact support_add_generic _ _ (by rwa [h]) (by rwa [h])

lemma Central.lands (c : W.Central s a l) (x : G.pt s) (hx : IsClosed {x.val.support})
    (z : Sp B) :
    (c.compatible.sum x).val.hom z ∈ W.chart.U := by
  have : IsFinite (Sp.map a) := (IsFinite.SpecMap_iff _).mpr c.finite
  obtain ⟨z', sz, e⟩ := (Sp.map a).isClosedMap.specializingMap
    (specializes_closedPoint (Sp.map a z))
  apply (sz.map (c.compatible.sum x).val.hom.continuous).mem_open W.chart.U.isOpen
  rw [Compatible.sum, images_add]
  · exact W.mem
  · rw [val_map, Scheme.pt.hom_map, Sp.map_comp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      e, show (Sp.map (Gauss.const σ R)) _ = closedPoint R
        from comap_closedPoint (Gauss.const σ R)]
    exact hx
  · rw [val_mkPt, Scheme.pt.hom_map, Scheme.Hom.comp_apply,
      Subsingleton.elim (Sp.map l z') (closedPoint L)]
    exact W.generic

lemma exists_expansion_closed (W : Weft G F L σ ι) (x : G.pt s)
    (hx : IsClosed {x.val.support}) : ∃ v, W.Expansion x v := by
  obtain ⟨B, _, a, l, c⟩ := W.exists_central s
  let sum := c.compatible.sum x
  have lands := c.lands x hx
  have aux (i : W.chart.I) :
      ∃ v : ι → Gauss σ R, sum.val.Reads (W.chart.z i) (∑ j, a (v j) * l (W.b j)) := by
    obtain ⟨z,h⟩ := sum.val.exists_reads_of_reg (fun t => W.chart.reg i _ (lands t))
    obtain ⟨v, rfl⟩ := c.unique.surjective z
    exact ⟨v, h⟩
  choose v hv using aux
  use v
  intro D _ a' l' e t p q hp hq
  obtain ⟨f, rfl, rfl⟩ := c.desc _ _ e
  rw [RingHom.comp_assoc, ← Scheme.pt.map_map] at hp
  rw [← Scheme.pt.map_map] at hq
  have ft : (s.map (a.comp (Gauss.const σ R))).map f = t := by
    rw [← p.property, hp, Scheme.pt.pt_map, Scheme.pt.pt_map, x.property]
  have eq : G.map f ft sum = p + q := by
    unfold sum Compatible.sum
    rw [map_add]
    exact congrArg₂ (· + ·) (pt.ext hp.symm) (pt.ext hq.symm)
  rw [← eq, val_map]
  constructor
  · intro z; exact lands (Sp.map f z)
  · intro i
    simpa using (hv i).map f

omit [IrreducibleSpace G.alg.X] in
lemma factor_closed (x : G.alg.X.pt R) :
    ∃ (z : G.alg.X), IsClosed {z} ∧ ∃ f, (G.alg.X.ptOs z).map f = x := by
  have := LocallyOfFiniteType.jacobsonSpace G.alg.π
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x.support).closure isClosed_closure.isLocallyClosed
  obtain ⟨i, hi⟩ := os_of_specializes (specializes_iff_mem_closure.mpr hz)
  exact ⟨z, hc, x.evalOs.comp i, by rw [← Scheme.pt.map_map, hi, Scheme.pt.ptOs_map_evalOs]⟩

lemma exists_expansion (W : Weft G F L σ ι) (x : G.pt s) :
    ∃ v, W.Expansion x v := by
  obtain ⟨z,hc,f,e⟩ := factor_closed (G := G) x.val
  let t := G.alg.π.pt (G.alg.X.ptOs z)
  let y : G.pt t := G.mkPt _ rfl
  obtain ⟨v,hv⟩ := W.exists_expansion_closed y (by simpa [y])
  have hf : t.map f = s := by unfold t; rw [← Scheme.pt.pt_map, e, x.property]
  rw [← show G.map f hf y = x from pt.ext e]
  exact ⟨_, hv.map f hf⟩

lemma Expansion.test {x : G.pt s} {v : W.chart.I → ι → Gauss σ R}
    (h : W.Expansion x v) (e : W.Compatible s a l) :
    (∀ z, (e.sum x).val.hom z ∈ W.chart.U) ∧
    ∀ i, (e.sum x).val.Reads (W.chart.z i) (∑ j, a (v i j) * l (W.b j)) :=
  h _ _ _ e (G.map _ rfl x) (G.mkPt _ e.basePt.symm) rfl rfl

lemma Expansion.unique {x : G.pt s} {v v' : W.chart.I → ι → Gauss σ R}
    (h : W.Expansion x v) (h' : W.Expansion x v') : v = v' := by
  obtain ⟨B, _, a, l, c⟩ := W.exists_central s
  funext i
  exact c.unique.injective
    (((h.test c.compatible).2 i).unique ((h'.test c.compatible).2 i))

lemma Expansion.separates {x x' : G.pt s} {v : W.chart.I → ι → Gauss σ R}
    (h : W.Expansion x v) (h' : W.Expansion x' v) : x = x' := by
  obtain ⟨B, _, a, l, c⟩ := W.exists_central s
  have e : c.compatible.sum x = c.compatible.sum x' :=
    pt.ext <| W.chart.pt_ext_of_reads
      (h.test c.compatible).1 (h'.test c.compatible).1 (by simp) _
      (h.test c.compatible).2 (h'.test c.compatible).2
  let f := a.comp (Gauss.const σ R)
  have : IsSchemeTheoreticallyDominant (Sp.map f) :=
    dense_specMap (CommRingCat.ofHom f) (c.inj.comp Gauss.const_injective)
  refine pt.ext (Scheme.pt.ext (ext_of_dense G.alg.π
    (congrArg Scheme.pt.hom (x.property.trans x'.property.symm)) (Sp.map f) ?_))
  exact congrArg (fun z => z.val.hom) (add_right_cancel e)

variable (W)

def row (x : G.alg.X.pt R) : W.chart.I → ι → Gauss σ R :=
  (W.exists_expansion (G.mkPt x rfl)).choose

lemma row_expansion (x : G.pt s) : W.Expansion x (W.row x.val) := by
  obtain ⟨x,h⟩ := x
  subst s
  exact (W.exists_expansion (G.mkPt x rfl)).choose_spec

def separator (i : W.chart.I × ι) : Separator σ G.alg.X where
  val x := W.row x i.1 i.2
  natural x f := congrFun (congrFun
    ((W.row_expansion _).unique ((W.row_expansion (G.mkPt x rfl)).map f rfl)) i.1) i.2

lemma separates (x y : G.alg.X.pt R) (e : G.alg.π.pt x = G.alg.π.pt y)
    (h : ∀ i, (W.separator i).val x = (W.separator i).val y) :
    x = y := by
  have w : W.row x = W.row y := funext (fun a => funext (fun b => h (a,b)))
  have h' := W.row_expansion (G.mkPt x e)
  rw [val_mkPt, w] at h'
  exact congrArg pt.val (h'.separates (W.row_expansion (G.mkPt y rfl)))

end Weft

lemma essFT_generic {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] :
    (f.pt (gpt X)).toRingHom.EssFiniteType := by
  let x := genericPoint X
  change (f.pt (X.ptOs x)).toRingHom.EssFiniteType
  rw [Scheme.pt_ptOs, Sp.toRingHom_map]
  apply RingHom.EssFiniteType.comp _ (LocallyOfFiniteType.stalkMap f x)
  let := (((Sp k).ptOs (f x)).toRingHom).toAlgebra
  let p : PrimeSpectrum k := f x
  let := p.isPrime
  have : IsLocalization p.asIdeal.primeCompl ((Sp k).Os (f x)) :=
    Sp.isLocalization_ptOs (f x)
  exact @Algebra.EssFiniteType.of_isLocalization k ((Sp k).Os (f x))
    _ _ _ p.asIdeal.primeCompl this

variable (G : AGp (Sp k)) [IsIntegral G.alg.X] [IsProper G.alg.π]

lemma projective_of_factorial (h : ∀ x : G.alg.X, UniqueFactorizationMonoid (G.alg.X.Os x)) :
    IsProjective G.alg.π := by
  classical
  let L := FF G.alg.X
  let y := gpt G.alg.X
  let : Algebra k L := (G.alg.π.pt y).toRingHom.toAlgebra
  have : Algebra.EssFiniteType k L := essFT_generic _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  let F := IntermediateField.adjoin k (Set.range (Subtype.val (p := (· ∈ s))))
  have : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k F L
  have : Module.Finite F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let j' : F ≃ₐ[k] FractionRing (MvPolynomial s k) := hs.1.aevalEquivField.symm
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    G.alg.X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint G.alg.X)) isOpen_univ
  obtain ⟨chart, rfl⟩ := AChart.exists_chart (f := G.alg.π) (U := U) hU
  let W : Weft G F L s (Fin (Module.finrank F L)) := {
    j := Gauss.rat.comp j'.toAlgHom.toRingHom
    j_eq := fun a => by
      change Gauss.rat (j' (algebraMap k F a)) = _
      rw [j'.commutes, IsScalarTower.algebraMap_apply k (MvPolynomial s k)
        (FractionRing _) a, Gauss.rat_poly]
      rfl
    b := Module.finBasis F L
    y := y
    over := IsScalarTower.algebraMap_eq k F L
    generic := Scheme.pt.support_ptOs _
    chart := chart
    mem := hx }
  exact projective_of_separates _ W.separator W.separates h

end OAI.NumberTheory.Transcendence.AGp.Coverage

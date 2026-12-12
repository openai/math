module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTame
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Renders
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.Geo.Proj.Normalization
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine

/-! Port for Premeasurement, from:
* `One/M/Fam/Seed`
* `One/M/Fam/Trial`
-/

section

/-!
# Seeds for the measuring construction

Starting with the Farm, we choose sections for a pencil. Later we'll
take a parameter curve inside the associated family, with a simplex
degeneration and prescribed monodromy.

We use:
* Noether normalization, to get a finite map onto projective space.
  The product of all coordinate sections will give the simplex
  hypersurface. We arrange that it contains all boundary components,
  via coordinate 0; in fact that coordinate vanishes to higher order
  along the boundary.
* Bertini, to get a section transverse to the boundary.
* We have a section nonvanishing precisely on our main affine open,
  its complement the boundary-at-infinity. We set up perturbations on
  this affine using quadratic monomials, with the corresponding
  global sections vanishing to high order at infinity. We'll include
  the simplex section as one more perturbation.

Also basic operations on the equations defined by such data.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation
variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

open SFT Scheme.Hom

variable (F : Farm ζ)

abbrev FrameMap := F.X.X ⟶ PSpace (Fin (F.r+2))

variable {F}

def simplex (x : FrameMap F) : F.X.X.Raw := x.rawMap (∏ i, PSpace.X i)

def bundle (x : FrameMap F) : F.X.X.Line := x.lineMap (PSpace.O1 _ ^ (F.r+2))

open IsLocalRing

def High (F : Farm ζ) (g : F.X.X.Raw) : Prop :=
  ∀ z, z ∉ F.U → g z ∈ maximalIdeal (F.X.X.Os z) ^ 2

abbrev AC (F : Farm ζ) := F.A.baseChange (Sp.map (ζ))

def affineMap (F : Farm ζ) : (AC F).X ⟶ F.X.X :=
  (F.A.cart _).hom ≫ (F.X.openImm F.U).hom

structure Seed (F : Farm ζ) (σ : Type) [Fintype σ] where
  x : FrameMap F
  finite : IsFinite (prod.lift F.X.π x)
  surj : Surjective (prod.lift F.X.π x)
  first (z) : x z ∈ PSpace.chart 0 → z ∈ F.W
  b : F.X.X.Raw
  g : F.X.X.Raw
  h : σ → F.X.X.Raw
  reg_b : (bundle x).Reg b
  reg_g : (bundle x).Reg g
  reg_h (j) : (bundle x).Reg (h j)
  unit_b (z) : IsUnit (b z) ↔ z ∈ F.U
  high_b : High F b
  high_h (j) : High F (h j)
  simplex : ∃ j, h j = simplex x
  transverse : ∃ I : F.X.X.IdealSheafData,
    (∀ z, I.stalk z = Ideal.span {g z}) ∧ F.X.π.SNC (fun j ↦ Option.elim j I F.D)
  renders : (AC F).Renders (fun j ↦ (affineMap F).rawMap (h j * F.X.X.rinv b))

open LineBundle

section existence

variable (F)

lemma affineMap_mem (z : (AC F).X) : affineMap F z ∈ F.U :=
  ((F.A.cart _).hom z).property

private lemma dimension : topologicalKrullDim F.X.X = F.d := by
  obtain ⟨z⟩ : Nonempty (F.A.pt (Sp.pt ζ)) := inferInstance
  have : Nonempty F.X.X := ⟨(F.X.openImm F.U).hom z.val.support⟩
  simp [dim_eq_iSup_rdim F.X.π, F.dim, Farm.d]

private lemma dense_W : Dense (F.W : Set F.X.X) := by
  have h (s : Finset (Fin F.n)) :
      Dense (⋂ i ∈ s, ((F.D i).support : Set F.X.X)ᶜ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (F.snc.isCartier i).dense_compl.inter_of_isOpen_left ih
        (F.D i).support.isClosed.isOpen_compl
  exact (h .univ).mono fun z hz ↦ (F.memW z).mpr fun i ↦
    Set.mem_iInter₂.mp hz i (Finset.mem_univ i)

/-- A very ample bundle with a section nonvanishing precisely on U. -/
private def Framing (L : F.X.X.Line) : Prop :=
  L.IsVeryAmple F.X.π ∧ ∃ w, L.Reg w ∧ ∀ z, IsUnit (w z) ↔ z ∈ F.U

private lemma exists_framing : ∃ L, Framing F L := by
  obtain ⟨ι,_,e,i,he,h⟩ := F.hyperplane
  refine ⟨_, ⟨ι,‹_›,e,inferInstance,.refl _⟩, _, (PSpace.reg_X i).pull e, ?_⟩
  intro z
  rw [isUnit_rawMap, PSpace.isUnit_X, h]

variable {F}

private lemma Framing.pow {L} (h : Framing F L) {n : ℕ} (hn : 0 < n) :
    Framing F (L ^ n) :=
  let ⟨ha,w,hw,hu⟩ := h
  ⟨ha.pow hn, w ^ n, hw.pow n, fun z ↦ (isUnit_pow_iff hn.ne').trans (hu z)⟩

private lemma Framing.of_iso {L M} (h : Framing F L) (e : L.Isomorphic M) :
    Framing F M := by
  obtain ⟨ha,w,hw,hu⟩ := h
  refine ⟨ha.of_isomorphic e, ?_⟩
  obtain ⟨u,rfl⟩ := e
  refine ⟨_, reg_principal_mul.mpr hw, fun z ↦ ?_⟩
  rw [Pi.mul_apply, IsUnit.mul_iff, and_iff_right (LineBundle.isUnit_apply u z), hu]

private lemma high_pow {w : F.X.X.Raw} (hu : ∀ z, IsUnit (w z) → z ∈ F.U)
    {n : ℕ} (hn : 2 ≤ n) : High F (w ^ n) :=
  fun z hz ↦ Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow (mt (hu z) hz) _)

/-- Supply the first section for Noether normalization. -/
private lemma exists_first [Infinite k₀] (F : Farm ζ) :
    ∃ L, Framing F L ∧ ∃ v, L.Reg v ∧ High F v ∧ (∀ z, IsUnit (v z) → z ∈ F.W) ∧
      Dense (F.X.X.unitOpen v : Set F.X.X) := by
  obtain ⟨M,h⟩ := exists_framing F
  obtain ⟨n,hn,w,hw,hd,hle⟩ := ((Filter.eventually_gt_atTop 0).and
    (h.1.isAmple.eventually_dense 1 (dense_W F))).exists
  rw [mul_one] at hw
  have hv z (hz : IsUnit (w z)) : z ∈ F.W := hle (hw.mem_unitOpen.mpr hz)
  refine ⟨_, (h.pow hn).pow (n := 2) (by decide), w ^ 2, hw.pow 2,
    high_pow (fun z hz ↦ F.W_le_U (hv z hz)) le_rfl,
    fun z hz ↦ hv z ((isUnit_pow_iff (n := 2) (by decide)).mp hz),
    hd.mono fun z hz ↦ (hw.pow 2).mem_unitOpen.mpr ((hw.mem_unitOpen.mp hz).pow _)⟩

private lemma exists_frameMap [Infinite k₀] (F : Farm ζ) :
    ∃ x : FrameMap F, IsFinite (prod.lift F.X.π x) ∧ Surjective (prod.lift F.X.π x) ∧
      (∀ z, x z ∈ PSpace.chart 0 → z ∈ F.W) ∧ High F (simplex x) ∧
      Framing F (x.lineMap (PSpace.O1 _)) := by
  have := IsProjective.isProper F.X.π
  obtain ⟨L,h,v,hv,high,van,hd⟩ := exists_first F
  obtain ⟨t,ht,rfl,f,s⟩ :=
    h.1.noether_normalization F.X.π (dimension F) hv hd
  let hc := ht.hasCoords
  refine ⟨ht.hom, f, s, fun z hz ↦ van z ((hc.mem_chart _ z).mp hz), ?_,
    h.of_iso (hc.lineMap_isomorphic ht.reg).symm⟩
  intro z hz
  apply Ideal.mem_of_dvd _ _ (high z hz)
  apply map_dvd (Pi.evalRingHom F.X.X.Os z)
  change _ ∣ ht.hom.rawMap (∏ i, PSpace.X i)
  refine dvd_trans ?_ (map_dvd ht.hom.rawMap (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)))
  rw [← hc.unit_mul]
  simp

private lemma affineMap_mono {T : Scheme} (f : F.X.X ⟶ T) [Mono (prod.lift F.X.π f)] :
    Mono (prod.lift (AC F).π (affineMap F ≫ f)) := by
  rw [affineMap, Category.assoc]
  have : Mono (prod.lift F.A.π ((F.X.openImm F.U).hom ≫ f)) := by
    rw [← (F.X.openImm F.U).over, ← prod.comp_lift]
    infer_instance
  exact (isPullback_prodLift_of_isPullback (F.A.cart _).pb _).mono_snd_of_mono

private lemma exists_transverse [Infinite k₀] {L : F.X.X.Line} (h : L.IsVeryAmple F.X.π) :
    ∃ g, L.Reg g ∧ ∃ I : F.X.X.IdealSheafData,
      (∀ z, I.stalk z = Ideal.span {g z}) ∧ F.X.π.SNC (fun j ↦ Option.elim j I F.D) := by
  obtain ⟨ι,_,s,hs,e⟩ := isVeryAmple_iff.mp h
  let := Fintype.ofFinite ι
  obtain ⟨c,hc⟩ := (F.snc.bertini (reg_zero L) hs.reg
    (hs.hasCoords.jetSeparatesAt F.X.π)).exists
  simp only [zero_add] at hc
  exact ⟨_, F.X.π.reg_sum_spCoord hs.reg c, hc⟩

lemma reg_simplex (x : FrameMap F) : (bundle x).Reg (simplex x) := by
  apply Reg.pull
  simpa using reg_prod (fun i (_ : i ∈ Finset.univ) ↦ PSpace.reg_X (i : Fin (F.r+2)))

theorem exists_seed [Infinite k₀] (F : Farm ζ) : ∃ (σ : Type) (_ : Fintype σ), Nonempty (Seed F σ) := by
  classical
  obtain ⟨x,fin,sur,first,high,hx⟩ := exists_frameMap F
  let L := x.lineMap (PSpace.O1 _)
  have eL : bundle x = L ^ (F.r+2) := map_pow ..
  obtain ⟨ha,w,rw',wu⟩ := hx
  change F.X.X.Raw at w
  obtain ⟨ι,_,s,hs,emb⟩ := isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  obtain ⟨g,rg,trans⟩ := exists_transverse (L := bundle x) (by rw [eL]; exact ha.pow (by omega))
  let b := w ^ (F.r+2)
  let h (j : Option (Fin 2 → ι)) :=
    j.elim (simplex x) fun j ↦ (∏ k, s (j k)) * w ^ F.r
  have bu z : IsUnit (b z) ↔ z ∈ F.U := (isUnit_pow_iff (by omega)).trans (wu z)
  refine ⟨_,inferInstance,⟨x,fin,sur,first,b,g,h,eL.symm ▸ rw'.pow _,rg,
    ?_,bu,high_pow (fun z ↦ (wu z).mp) (by omega),?_,⟨none,rfl⟩,trans,?_⟩⟩
  · rintro (_|j)
    · exact reg_simplex x
    have p : (L ^ 2).Reg (∏ k, s (j k)) := by
      rw [pow_two, Fin.prod_univ_two]
      exact (hs.reg _).mul (hs.reg _)
    rw [eL, pow_add, mul_comm]
    exact p.mul (rw'.pow _)
  · rintro (_|j)
    · exact high
    intro z hz
    exact Ideal.mul_mem_left _ _ (high_pow (fun z ↦ (wu z).mp) F.lower z hz)
  · have := affineMap_mono hs.hom
    let u := (affineMap F).rawMap (w ^ F.r * F.X.X.rinv b)
    have hu z : IsUnit (u z) := by
      refine (isUnit_rawMap ..).mpr ?_
      have wz := (wu _).mpr (affineMap_mem F z)
      have bz := (bu _).mpr (affineMap_mem F z)
      exact (wz.pow F.r).mul (.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv bz)))
    apply (renders_quadratic (hs.hasCoords.comp (affineMap F)) _ hu).of_subfamily
    exact fun j ↦ ⟨some j, by simp [u,h,mul_assoc]⟩

end existence

namespace Seed

open Scheme.pt Scheme.IdealSheafData

variable {X S : Scheme.{0}} {k : Type} [Field k]

private lemma sncAt_sameJet [IsLocallyNoetherian X]
    {f : X ⟶ S} (x : X.pt k) {ι : Type} {D D' : ι → X.IdealSheafData}
    (h : f.SNCAt x.support D)
    (eqs : ∀ i, D i = D' i ∨ ∃ s t : X.Raw,
      (D i).stalk x.support = Ideal.span {s x.support} ∧
      (D' i).stalk x.support = Ideal.span {t x.support} ∧
      ∀ v : f.Tangent x, v.dualPt.eval s = v.dualPt.eval t) :
    f.SNCAt x.support D' := by
  classical
  choose s t hs ht eq using show ∀ i, ∃ s t : X.Raw,
      (D i).stalk x.support = Ideal.span {s x.support} ∧
      (D' i).stalk x.support = Ideal.span {t x.support} ∧
      ∀ v : f.Tangent x, v.dualPt.eval s = v.dualPt.eval t from by
    intro i
    rcases eqs i with e|h
    · obtain ⟨a,_,ha⟩ := h.principal i
      let s : X.Raw := Function.update 0 x.support a
      rw [← e, ha]
      exact ⟨s,s, by simp [s]⟩
    · exact h
  have jet (i) (v : f.Tangent x) : x.eval (s i) = x.eval (t i) ∧ v.raw (s i) = v.raw (t i) := by
    specialize eq i v
    rw [Tangent.eval_dualPt, Tangent.eval_dualPt] at eq
    exact Prod.mk.inj eq
  have mem (i) : x.support ∈ (D' i).support ↔ x.support ∈ (D i).support := by
    simp only [mem_support_iff_stalk_ne_top, ht, hs, Ne,
      Ideal.span_singleton_eq_top, ← x.eval_ne_zero_iff, (jet i 0).1]
  let j : active x.support D' → active x.support D :=
    fun i ↦ ⟨i, (mem i).mp i.property⟩
  have inj : Function.Injective j := fun _ _ e ↦ (have ee := congrArg Subtype.val e; Subtype.ext ee)
  exact ⟨h.finite,fun i ↦ (D' i).fg.fgAt _,
    fun i ↦ t i x.support,
    Coord.of_tangent_eq (fun i : active x.support D' ↦ s i) (fun i ↦ t i)
      ((h.coord_of_gens (fun i ↦ hs i)).restrict inj) (fun v i ↦ (jet i v).2), fun i ↦ ht i⟩

variable {σ : Type} [Fintype σ] (R : Seed F σ)

/-- Homogeneous combination with coefficients q,s,t. -/
def eqn (p : X ⟶ F.X.X) (q : X.Raw) (s : σ → X.Raw) (t : X.Raw) : X.Raw :=
  q * p.rawMap R.g + (∑ j, s j * p.rawMap (R.h j)) - t * p.rawMap R.b

lemma reg_eqn (p : X ⟶ F.X.X) {q : X.Raw} {s : σ → X.Raw} {t : X.Raw}
    (hq : X.RegOn Set.univ q) (hs : ∀ j, X.RegOn Set.univ (s j))
    (ht : X.RegOn Set.univ t) :
    (p.lineMap (bundle R.x)).Reg (R.eqn p q s t) :=
  Reg.sub
    (Reg.add
      (fun z ↦ (R.reg_g.pull p z).left_mul' (hq _ trivial))
      (reg_sum (fun j _ z ↦ ((R.reg_h j).pull p z).left_mul' (hs _ _ trivial))))
    (fun z ↦ (R.reg_b.pull p z).left_mul' (ht _ trivial))

lemma rawMap_eqn (i : S ⟶ X) (p : X ⟶ F.X.X) (q s t) :
    i.rawMap (R.eqn p q s t) =
      R.eqn (i ≫ p) (i.rawMap q) (fun j ↦ i.rawMap (s j)) (i.rawMap t) := by
  simp [eqn, comp_rawMap]

lemma eqn_scale (p : X ⟶ F.X.X) (q s t) (u : X.Raw) :
    R.eqn p (u * q) (fun j ↦ u * s j) (u * t) = u * R.eqn p q s t := by
  simp [eqn, mul_sub, mul_add, Finset.mul_sum, mul_assoc]

private lemma jet_high {g : F.X.X.Raw} (hg : High F g)
    {f : X ⟶ S} (p : X ⟶ F.X.X) {x : X.pt k} (hx : p x.support ∉ F.U)
    (v : f.Tangent x) :
    v.dualPt.eval (p.rawMap g) = 0 := by
  have hm : p.rawMap g x.support ∈ RingHom.ker x.evalOs ^ 2 := by
    rw [x.ker_evalOs_eq_maximalIdeal, rawMap_apply]
    exact Ideal.pow_right_mono
      (show (maximalIdeal _).map (p.mapOs x.support) ≤ maximalIdeal _ from
        Ideal.map_le_iff_le_comap.mpr (fun _ h ↦ mt (isUnit_map_iff _ _).mp h)) 2
      (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hg _ hx))
  have ev : x.eval (p.rawMap g) = 0 := Ideal.pow_le_self (by decide : 2 ≠ 0) hm
  rw [Tangent.eval_dualPt, ev, critical_of_mem_sq f hm v]
  rfl

def Center (s : σ → S.Raw) (t : S.Raw) (z : S) : Prop :=
  (∀ j, ¬ IsUnit (s j z)) ∧ ¬ IsUnit (t z)

/-- Equation with coefficients pulled from the base. -/
def equation (p : X ⟶ F.X.X) (f : X ⟶ S) (s : σ → S.Raw) (t : S.Raw) : X.Raw :=
  R.eqn p 1 (fun j ↦ f.rawMap (s j)) (f.rawMap t)

private lemma jet_center {f : X ⟶ S} (p : X ⟶ F.X.X) (s : σ → S.Raw) (t : S.Raw)
    (x : X.pt k) (v : f.Tangent x)
    (hx : p x.support ∉ F.U ∨ Center s t (f x.support)) :
    v.dualPt.eval (p.rawMap R.g) = v.dualPt.eval (R.equation p f s t) := by
  simp only [equation, eqn, one_mul, map_sub, map_add, map_sum, map_mul]
  rcases hx with hx|⟨hs,ht⟩
  · simp [jet_high R.high_b p hx v, jet_high (R.high_h _) p hx v]
  · have zero (a : S.Raw) (ha : ¬ IsUnit (a (f x.support))) : v.dualPt.eval (f.rawMap a) = 0 := by
      have ev : x.eval (f.rawMap a) = 0 := by
        by_contra hn
        exact ha ((f.isUnit_rawMap ..).mp ((x.eval_ne_zero_iff _).mp hn))
      rw [Tangent.eval_dualPt, ev, Tangent.raw_base]
      rfl
    simp [zero _ ht, fun j ↦ zero _ (hs j)]

/-- Along the boundary and over the center, the hypersurface is
relative SNC together with the pulled back D. -/
lemma sncAt_center {Y : Scheme.{0}} {i : Y ⟶ X} [IsLocallyNoetherian X]
    {p : X ⟶ F.X.X} {f : X ⟶ S} {q : S ⟶ Sp k₀}
    (pb : IsPullback p f F.X.π q)
    {s : σ → S.Raw} {t : S.Raw} (hi : i.IsHypersurface (R.equation p f s t))
    (y : Y) (hy : p (i y) ∉ F.U ∨ Center s t (f (i y))) :
    ((i ≫ f).SNCAt y (fun j ↦ (F.D j).comap (i ≫ p))) ∧
      (i ≫ f).rdim y = F.r := by
  let E (j : Option (Fin F.n)) := j.elim i.ker (fun j ↦ (F.D j).comap p)
  have snc : f.SNCAt (i y) E := by
    obtain ⟨I,hI,h⟩ := R.transverse
    generalize i y = z at hy ⊢
    let x := (X.ptOs z).map (residue (X.Os z))
    have e : x.support = z := (Scheme.pt.support_map ..).trans (support_ptOs _)
    rw [← e] at hy ⊢
    refine sncAt_sameJet x ((h.baseChange pb).sncAt _) ?_
    rintro (_|j)
    · exact .inr ⟨p.rawMap R.g, R.equation p f s t,
        by rw [stalk_comap, Option.elim_none, hI, Ideal.map_span, Set.image_singleton]; rfl,
        hi.stalk _, fun v ↦ R.jet_center p s t x v hy⟩
    · exact .inl rfl
  have hk : i.ker = ⨆ _j : Unit, E none := iSup_const.symm
  have := hi.closed
  have inj : Function.Injective (fun _ : Unit ↦ (none : Option (Fin F.n))) :=
    Function.injective_of_subsingleton _
  constructor
  · simpa only [E, Option.elim_some, comap_comp] using
      snc.stratum_range inj (Option.some_injective _) (by simp) hk
  · have hd := snc.rdim_stratum_range inj hk
    rw [rdim_baseChange pb, F.dim] at hd
    simpa using hd.symm

/-- The graphing function over the affine. -/
def graph (p : X ⟶ F.X.X) (s : σ → X.Raw) : X.Raw :=
  p.rawMap (R.g * F.X.X.rinv R.b) +
  ∑ j, s j * p.rawMap (R.h j * F.X.X.rinv R.b)

lemma rawMap_graph (i : S ⟶ X) (p : X ⟶ F.X.X) (s) :
    i.rawMap (R.graph p s) = R.graph (i ≫ p) (fun j ↦ i.rawMap (s j)) := by
  simp [graph, comp_rawMap]

lemma eqn_zero_iff {p : X ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U) (s : σ → X.Raw) (t : X.Raw) :
    R.eqn p 1 s t = 0 ↔ t = R.graph p s := by
  let u := p.rawMap (F.X.X.rinv R.b)
  have eq : p.rawMap R.b * u = 1 := by
    unfold u
    rw [rawMap_rinv]
    exact funext fun z ↦ Scheme.mul_rinv ((p.isUnit_rawMap ..).mpr ((R.unit_b _).mpr (hp z)))
  have hu : IsUnit u := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans eq)
  rw [eqn, one_mul, sub_eq_zero, eq_comm, ← hu.mul_left_inj,
    mul_assoc, eq, mul_one, graph, add_mul, Finset.sum_mul]
  simp [u, mul_assoc]

lemma reg_coeff {p : X ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U)
    {v : F.X.X.Raw} (hv : (bundle R.x).Reg v) :
    X.RegOn Set.univ (p.rawMap (v * F.X.X.rinv R.b)) :=
  fun z _ ↦ ((hv _).mul_rinv (R.reg_b _) ((R.unit_b _).mpr (hp z))).map p z

lemma reg_graph {p : X ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U)
    {s : σ → X.Raw} (hs : ∀ j, X.RegOn Set.univ (s j)) :
    X.RegOn Set.univ (R.graph p s) :=
  (R.reg_coeff hp R.reg_g).add fun z _ ↦ (X.regAtSubring z).sum_mem
    (fun j _ ↦ (hs j z trivial).mul (R.reg_coeff hp (R.reg_h j) z trivial))

/-- The associated complex perturbation. -/
def perturbation : Perturbation σ (AC F) where
  g := (affineMap F).rawMap (R.g * F.X.X.rinv R.b)
  h j := (affineMap F).rawMap (R.h j * F.X.X.rinv R.b)
  reg_g := R.reg_coeff (affineMap_mem F) R.reg_g
  reg_h j := R.reg_coeff (affineMap_mem F) (R.reg_h j)

lemma renders_perturbation : (AC F).Renders R.perturbation.h := R.renders

end Seed

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation

end
end
end

section

/-!
# Trial geometry

Given a seed we construct the family over its affine parameter space
(`Trial`). Here we show:

* Proper over the parameter space, with a polynomial good locus giving
  an SNC family of dimension r. All fibers are like this on the
  boundary at infinity.
* On U, the main affine open, the family is given by a graph.
* Thus smoothness over V (all parameters except the pencil coordinate),
  and good behavior of the boundary.

The good locus is used both here and on arbitrary curves later.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation
variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

open Scheme.Hom SFT

variable (k₀) in
abbrev V (σ : Type) := Sp (MvPolynomial σ k₀)

namespace V

variable {σ : Type}

variable (k₀) in
def π (σ : Type) : V k₀ σ ⟶ Sp k₀ := Sp.map MvPolynomial.C

instance [Finite σ] : IsSFT (π k₀ σ) := (Params σ k₀).sft
instance [Finite σ] : Smooth (π k₀ σ) := Params.smooth

def s (j : σ) : (V k₀ σ).Raw := Sp.raw (MvPolynomial.X j)

lemma reg_s (j : σ) : (V k₀ σ).RegOn Set.univ (s j) := fun _ _ ↦ Sp.regAt_raw ..

end V

open Polynomial

variable (k₀) in
abbrev Poly (σ : Type) := (MvPolynomial σ k₀)[X]

variable (k₀) in
abbrev P (σ : Type) := Sp (Poly k₀ σ)

namespace P

variable {σ : Type}

variable (k₀) in
def v (σ : Type) : P k₀ σ ⟶ V k₀ σ := Sp.map C

variable (k₀) in
def π (σ : Type) : P k₀ σ ⟶ Sp k₀ := v k₀ σ ≫ V.π k₀ σ

instance : IsSFT (v k₀ σ) := (aff _ _).sft

variable (k₀) in
def t (σ : Type) : (P k₀ σ).Raw := Sp.raw X

def s (j : σ) : (P k₀ σ).Raw := (v k₀ σ).rawMap (V.s j)

variable (k₀) in
lemma reg_t (σ : Type) : (P k₀ σ).RegOn Set.univ (t k₀ σ) := fun _ _ ↦ Sp.regAt_raw ..

lemma reg_s (j : σ) : (P k₀ σ).RegOn Set.univ (s j) :=
  fun z _ ↦ (V.reg_s j _ trivial).map _ z

lemma chart (x : P k₀ σ) : (v k₀ σ).Chart x (fun _ : Unit ↦ t k₀ σ x) :=
  Sp.chart_polynomial x

instance : Smooth (v k₀ σ) :=
  smooth_iff_forall_smoothAt.mpr fun x ↦ (chart x).smoothAt

instance [Finite σ] : IsSFT (π k₀ σ) := by unfold π; infer_instance
instance [Finite σ] : Smooth (π k₀ σ) := by unfold π; infer_instance

variable {T : Scheme.{0}}

lemma exists_map (b : T ⟶ V k₀ σ) {w : T.Raw} (hw : T.RegOn Set.univ w) :
    ∃ a : T ⟶ P k₀ σ, a ≫ v k₀ σ = b ∧ a.rawMap (t k₀ σ) = w := by
  let r := T.regOnSubring Set.univ
  let e := eval₂RingHom (b.spCoord.codRestrict r (fun p z _ ↦ b.regAt_spCoord p z)) ⟨w,hw⟩
  obtain ⟨a,ha⟩ := exists_spCoord (r.subtype.comp e) fun p ↦ (e p).property
  refine ⟨a, ext_spCoord _ _ (fun p ↦ ?_), ?_⟩
  · rw [v, spCoord_comp_map, ha]
    simp [e]
    rfl
  · change a.spCoord X = _
    rw [ha]
    simp [e]

lemma hom_ext {a d : T ⟶ P k₀ σ} (e : a ≫ v k₀ σ = d ≫ v k₀ σ)
    (h : a.rawMap (t k₀ σ) = d.rawMap (t k₀ σ)) : a = d := by
  refine ext_spCoord _ _ (RingHom.congr_fun ?_)
  refine Polynomial.ringHom_ext (fun p ↦ ?_) h
  rw [← spCoord_comp_map, ← spCoord_comp_map]
  rw [← v, e]

lemma exists_map' [Finite σ] (p : T ⟶ Sp k₀) {u : σ → T.Raw} {w : T.Raw}
    (hu : ∀ j, T.RegOn Set.univ (u j)) (hw : T.RegOn Set.univ w) :
    ∃ a : T ⟶ P k₀ σ, (a ≫ π k₀ σ = p) ∧ (∀ j, a.rawMap (s j) = u j) ∧ a.rawMap (t k₀ σ) = w := by
  obtain ⟨a,hv,ht⟩ := exists_map (Params.lift p u hu) hw
  refine ⟨a, ?_, fun j ↦ ?_, ht⟩
  · rw [π, ← Category.assoc, hv]; exact Params.lift_π ..
  rw [s, ← RingHom.comp_apply, ← comp_rawMap, hv]
  exact Params.rawMap_lift ..

variable (k₀) in
lemma exists_center (σ : Type) [Finite σ] : ∃ z, Seed.Center (s (σ := σ)) (t k₀ σ) z := by
  obtain ⟨a,_,hs,ht⟩ := exists_map' (σ := σ) (𝟙 (Sp k₀))
    (fun _ ↦ (Sp k₀).regOn_zero _) ((Sp k₀).regOn_zero _)
  let z : Sp k₀ := IsLocalRing.closedPoint k₀
  refine ⟨a z, fun j ↦ ?_, ?_⟩
  · rw [← isUnit_rawMap, hs, Pi.zero_apply]
    exact not_isUnit_zero
  · rw [← isUnit_rawMap, ht, Pi.zero_apply]
    exact not_isUnit_zero

end P

/-- The total space of our pencil family. -/
structure Trial (F : Farm ζ) (σ : Type) [Fintype σ] extends Seed F σ where
  S : SchFT k₀
  p : S.X ⟶ F.X.X
  f : S.X ⟶ P k₀ σ
  p_over : p ≫ F.X.π = S.π
  f_over : f ≫ P.π k₀ σ = S.π
  equation : (pullback.lift p f (p_over.trans f_over.symm)).IsHypersurface
    (toSeed.equation (pullback.fst _ _) (pullback.snd _ _) P.s (P.t k₀ σ))

section
variable {S X T T' : Scheme.{0}} (x : X ⟶ S) {d : T ⟶ S} {e : T' ⟶ S}
    (u : T ⟶ T') (h : u ≫ e = d)

def boxMap (x : X ⟶ S) (u : T ⟶ T') (h : u ≫ e = d) : pullback x d ⟶ pullback x e :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ u)
    (by rw [Category.assoc,h,pullback.condition])

@[reassoc (attr := simp)]
lemma boxMap_fst : boxMap x u h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma boxMap_snd : boxMap x u h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ u :=
  pullback.lift_snd ..

lemma boxPB : IsPullback (boxMap x u h) (pullback.snd _ _) (pullback.snd _ _) u := by
  refine .of_right ?_ (boxMap_snd ..) (IsPullback.of_hasPullback _ _)
  rw [boxMap_fst,h]
  exact IsPullback.of_hasPullback _ _

end

namespace Trial

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_snd_assoc

variable {σ : Type} [Fintype σ] {F : Farm ζ}

local instance ambient_sft :
    IsSFT ((pullback.snd _ _) : pullback F.X.π (P.π k₀ σ) ⟶ _) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback F.X.π (P.π k₀ σ)) inferInstance

lemma of_seed (R : Seed F σ) : Nonempty (Trial F σ) := by
  have reg : (((pullback.fst _ _) : pullback F.X.π (P.π k₀ σ) ⟶ _).lineMap (bundle R.x)).Reg
      (R.equation (pullback.fst _ _) (pullback.snd _ _) P.s (P.t k₀ σ)) :=
    R.reg_eqn _ ((pullback F.X.π (P.π k₀ σ)).regOn_one _)
      (fun j z _ ↦ (P.reg_s j _ trivial).map _ z)
      (fun z _ ↦ (P.reg_t k₀ σ _ trivial).map _ z)
  obtain ⟨S,i,hi⟩ := (⟨_, (pullback.snd _ _) ≫ P.π k₀ σ⟩ : SchFT k₀).exists_isHypersurface reg
  refine ⟨R, S, i.hom ≫ pullback.fst _ _, i.hom ≫ pullback.snd _ _,
    by rw [Category.assoc,pullback.condition]; exact i.over,
    by rw [Category.assoc]; exact i.over, ?_⟩
  convert hi using 1
  apply pullback.hom_ext <;> simp

theorem exists_trial [Infinite k₀] (F : Farm ζ) : ∃ (σ : Type) (_ : Fintype σ), Nonempty (Trial F σ) := by
  obtain ⟨σ,_,⟨R⟩⟩ := exists_seed F
  exact ⟨σ,_,of_seed R⟩

variable (A : Trial F σ)

lemma square : A.p ≫ F.X.π = A.f ≫ P.π k₀ σ :=
  A.p_over.trans A.f_over.symm

instance : IsClosedImmersion (pullback.lift A.p A.f A.square) := A.equation.closed

instance : IsProper A.f := by
  have : IsProper ((pullback.snd _ _) : pullback F.X.π (P.π k₀ σ) ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback F.X.π (P.π k₀ σ))
      (IsProjective.isProper F.X.π)
  rw [← pullback.lift_snd A.p A.f A.square]; infer_instance

def GoodAt (x : A.S.X) : Prop :=
  A.f.SNCAt x (fun j ↦ (F.D j).comap A.p) ∧ A.f.rdim x = F.r

lemma goodAt_center (x : A.S.X)
    (hx : A.p x ∉ F.U ∨ Seed.Center P.s (P.t k₀ σ) (A.f x)) : A.GoodAt x := by
  have := LocallyOfFiniteType.isLocallyNoetherian
    (((pullback.snd _ _) : pullback F.X.π (P.π k₀ σ) ⟶ _) ≫ P.π k₀ σ)
  simpa only [GoodAt, pullback.lift_fst, pullback.lift_snd] using A.toSeed.sncAt_center
    (IsPullback.of_hasPullback F.X.π (P.π k₀ σ)) A.equation x
    (by rw [← comp_apply, ← comp_apply, pullback.lift_fst, pullback.lift_snd]; exact hx)

lemma isOpen_goodAt : IsOpen {x | A.GoodAt x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨snc,dim⟩
  exact (snc.eventually.and snc.smoothAt.eventually_rdim).mono fun _ h ↦
    ⟨h.1,h.2.trans dim⟩

lemma exists_q : ∃ q : Poly k₀ σ, q ≠ 0 ∧
    ∀ x, IsUnit (Sp.raw q (A.f x)) → A.GoodAt x := by
  have op := (A.f.isClosedMap _ A.isOpen_goodAt.isClosed_compl).isOpen_compl
  obtain ⟨z,hz⟩ := P.exists_center k₀ σ
  obtain ⟨_,⟨q,rfl⟩,mem,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := z) (by rintro ⟨x,h,rfl⟩; exact h (A.goodAt_center x (.inr hz))) op
  refine ⟨q, fun e ↦ mem (e.symm ▸ z.asIdeal.zero_mem), fun x hx ↦ ?_⟩
  by_contra bad
  exact sub ((Sp.raw_unit_iff ..).mp hx) ⟨x,bad,rfl⟩

def q : Poly k₀ σ := A.exists_q.choose

lemma q_ne : A.q ≠ 0 := A.exists_q.choose_spec.1

lemma goodAt_q (x : A.S.X) (hx : IsUnit (Sp.raw A.q (A.f x))) :
    A.GoodAt x := A.exists_q.choose_spec.2 x hx

/-! ## Graph -/

/-- Family projection, omitting the pencil coordinate. -/
def v : A.S.X ⟶ V k₀ σ := A.f ≫ P.v k₀ σ

def t : A.S.X.Raw := A.f.rawMap (P.t k₀ σ)

lemma reg_t : A.S.X.RegOn Set.univ A.t :=
  fun z _ ↦ (P.reg_t k₀ σ _ trivial).map A.f z

variable {Z : Scheme.{0}}

private lemma factors_iff {p : Z ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U)
    (b : Z ⟶ P k₀ σ) (sq : p ≫ F.X.π = b ≫ P.π k₀ σ) :
    (∃ i, i ≫ A.p = p ∧ i ≫ A.f = b) ↔
      b.rawMap (P.t k₀ σ) =
        A.toSeed.graph p (fun j ↦ (b ≫ P.v k₀ σ).rawMap (V.s j)) := by
  have eq : (pullback.lift p b sq).rawMap
      (A.toSeed.equation (pullback.fst _ _) (pullback.snd _ _) P.s (P.t k₀ σ)) =
      A.toSeed.eqn p 1 (fun j ↦ (b ≫ P.v k₀ σ).rawMap (V.s j)) (b.rawMap (P.t k₀ σ)) := by
    simp only [Seed.equation, Seed.rawMap_eqn, pullback.lift_fst, map_one,
      ← RingHom.comp_apply, ← comp_rawMap, pullback.lift_snd]
    simp only [P.s, comp_rawMap, RingHom.comp_apply]
  rw [← A.toSeed.eqn_zero_iff hp, ← eq]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    rw [show pullback.lift (i ≫ A.p) (i ≫ A.f) sq = i ≫ pullback.lift A.p A.f A.square from
      pullback.hom_ext (by simp) (by simp), comp_rawMap, RingHom.comp_apply, A.equation.eq_zero, map_zero]
  · intro h
    obtain ⟨i,e⟩ := A.equation.lift _ h
    exact ⟨i,
      by simpa only [Category.assoc, pullback.lift_fst] using e =≫ (pullback.fst _ _),
      by simpa only [Category.assoc, pullback.lift_snd] using e =≫ (pullback.snd _ _)⟩

lemma graph_lift {p : Z ⟶ F.X.X} (hp : ∀ z, p z ∈ F.U) (v : Z ⟶ V k₀ σ)
    (sq : p ≫ F.X.π = v ≫ V.π k₀ σ) :
    ∃ i : Z ⟶ A.S.X, i ≫ A.p = p ∧ i ≫ A.v = v := by
  obtain ⟨b,hv,ht⟩ := P.exists_map v
    (A.toSeed.reg_graph hp (fun j z _ ↦ (V.reg_s j _ trivial).map v z))
  obtain ⟨i,rfl,rfl⟩ := (A.factors_iff hp b
    (by rw [P.π,← Category.assoc,hv,sq])).mpr (by rw [ht,hv])
  exact ⟨i,rfl,(Category.assoc ..).symm.trans hv⟩

lemma graph_formula (i : Z ⟶ A.S.X) (hp : ∀ z, (i ≫ A.p) z ∈ F.U) :
    i.rawMap A.t = A.toSeed.graph (i ≫ A.p) (fun j ↦ (i ≫ A.v).rawMap (V.s j)) := by
  have := (A.factors_iff hp (i ≫ A.f) (by simp only [Category.assoc,A.square])).mp ⟨i,rfl,rfl⟩
  rwa [Category.assoc, comp_rawMap i A.f, RingHom.comp_apply] at this

lemma graph_ext {a b : Z ⟶ A.S.X}
    (ha : ∀ z, (a ≫ A.p) z ∈ F.U)
    (hp : a ≫ A.p = b ≫ A.p) (hv : a ≫ A.v = b ≫ A.v) : a = b := by
  have hf : a ≫ A.f = b ≫ A.f := by
    refine P.hom_ext (by simpa [v] using hv) ?_
    simp only [comp_rawMap, RingHom.comp_apply]
    rw [← t]
    rw [A.graph_formula a ha, A.graph_formula b (by rwa [← hp]), hp, hv]
  rw [← cancel_mono (pullback.lift A.p A.f A.square)]
  exact pullback.hom_ext (by simpa) (by simpa)

/-- S as an object over X. -/
def projection : A.S ⟶ F.X := ⟨A.p, A.p_over⟩

lemma v_over : A.v ≫ V.π k₀ σ = A.S.π := by rw [v, Category.assoc]; exact A.f_over

/-- Cartesian graph characterization over an open. -/
lemma isPullback_open (U : F.X.X.Opens) (h : U ≤ F.U) :
    IsPullback (A.projection.openSub _ U le_rfl).hom
      ((A.S.openImm _).hom ≫ A.v)
      (F.X.openSub U).π (V.π k₀ σ) := by
  have sq : IsPullback (A.projection.openSub _ U le_rfl).hom
      (A.S.openImm _).hom _ A.p := A.projection.isPullback_openSub U
  refine .mk' ?_ ?_ ?_
  · rw [Category.assoc, A.v_over, (A.projection.openSub _ U le_rfl).over,
      (A.S.openImm _).over]
  · intro T a b ep ev
    apply sq.hom_ext ep
    apply A.graph_ext
    · rw [Category.assoc, ← sq.w]
      intro z
      exact h ((A.projection.openSub _ U le_rfl).hom (a z)).property
    · rw [Category.assoc, Category.assoc, ← sq.w, ← Category.assoc, ep, Category.assoc]
    · simpa using ev
  · intro T a b eq
    obtain ⟨i,ep,ev⟩ := A.graph_lift (p := a ≫ (F.X.openImm U).hom)
      (fun z ↦ h (a z).property) b (by rw [Category.assoc, (F.X.openImm U).over, eq])
    exact ⟨sq.lift a i ep.symm, sq.lift_fst .., (sq.lift_snd_assoc ..).trans ev⟩

/-- The open graph part and its two projections. -/
abbrev G := A.S.openSub (A.projection.hom ⁻¹ᵁ F.U)

def i : A.G ⟶ A.S := A.S.openImm _

def a : A.G ⟶ F.A := A.projection.openSub _ _ le_rfl

instance : IsOpenImmersion A.i.hom := by unfold i; infer_instance

lemma graph_square : IsPullback A.a.hom (A.i.hom ≫ A.v) F.A.π (V.π k₀ σ) :=
  A.isPullback_open _ le_rfl

lemma graph_p : A.a.hom ≫ (F.X.openImm F.U).hom = A.i.hom ≫ A.p :=
  (A.projection.isPullback_openSub F.U).w

lemma range_i (x : A.S.X) (hx : A.p x ∈ F.U) : x ∈ Set.range A.i.hom :=
  ⟨⟨x,hx⟩,rfl⟩

lemma goodAt_boundary (x : A.S.X) (hx : A.p x ∉ F.U) : A.GoodAt x :=
  A.goodAt_center x (.inl hx)

lemma snc_v : A.v.SNC (fun j ↦ (F.D j).comap A.p) := by
  refine snc_iff.mpr fun x ↦ ?_
  by_cases hx : A.p x ∈ F.U
  · obtain ⟨y,rfl⟩ := A.range_i x hx
    apply SNCAt.of_open
    have h := F.snc.precomp (F.X.openImm F.U).hom
    rw [(F.X.openImm F.U).over] at h
    simpa only [← Scheme.IdealSheafData.comap_comp, A.graph_p]
      using (h.baseChange A.graph_square).sncAt y
  · exact (A.goodAt_boundary x hx).1.postcomp ((P.v k₀ σ).smoothAt _)

instance : Smooth A.v := A.snc_v.smooth

lemma snc_total : A.S.π.SNC (fun j ↦ (F.D j).comap A.p) := by
  rw [← A.v_over]
  exact A.snc_v.postcomp _

lemma smooth_total : Smooth A.S.π := A.snc_total.smooth

lemma dim_v (x : A.S.X) : A.v.rdim x = F.d := by
  by_cases hx : A.p x ∈ F.U
  · obtain ⟨y,rfl⟩ := A.range_i x hx
    have : Smooth F.A.π := by rw [← (F.X.openImm F.U).over]; infer_instance
    have h := rdim_baseChange A.graph_square y
    rw [rdim_comp, rdim_of_etale, zero_add] at h
    rw [h, ← (F.X.openImm F.U).over, rdim_comp, rdim_of_etale, zero_add, F.dim]
  · have h := A.goodAt_boundary x hx
    rw [v, h.1.smoothAt.rdim_comp ((P.v k₀ σ).smoothAt _), h.2, (P.chart _).rdim]
    simp [Farm.d]

open SFT in
lemma complexGraph :
    ∃ j : ((AC F).prod (Params σ ℂ)).X ⟶ A.G.X,
      IsPullback j ((AC F).snd (Params σ ℂ)).hom
        (A.i.hom ≫ A.v) (Params.cart σ (ζ)).hom ∧
      j.rawMap (A.i.hom.rawMap A.t) = A.toSeed.perturbation.total := by
  let k := ζ
  let r := ((AC F).fst (Params σ ℂ)).hom
  let s := ((AC F).snd (Params σ ℂ)).hom
  let u : (Params σ ℂ).X ⟶ V k₀ σ := (Params.cart σ k).hom
  let c := (F.A.cart (Sp.map k)).hom
  have hu : u ≫ V.π k₀ σ = (Params σ ℂ).π ≫ Sp.map k := (Params.cart σ k).pb.w
  let j := A.graph_square.lift (r ≫ c) (s ≫ u) (by
    rw [Category.assoc,Category.assoc,hu,
      show c ≫ F.A.π = _ from (F.A.cart _).pb.w]
    exact (prod_pb ..).w_assoc _)
  have ja : j ≫ A.a.hom = r ≫ c := A.graph_square.lift_fst ..
  have jv : j ≫ A.i.hom ≫ A.v = s ≫ u := A.graph_square.lift_snd ..
  have jp : j ≫ A.i.hom ≫ A.p = r ≫ affineMap F := by
    rw [← A.graph_p, ← Category.assoc, ja, Category.assoc]
    rfl
  refine ⟨j, .of_right ?_ jv A.graph_square, ?_⟩
  · rw [ja,hu]
    exact (prod_pb ..).paste_horiz (F.A.cart _).pb
  · rw [A.graph_formula A.i.hom (fun z ↦ z.property), Seed.rawMap_graph, jp]
    have es (n : σ) : j.rawMap ((A.i.hom ≫ A.v).rawMap (V.s n)) =
        s.rawMap (Params.x ℂ n) := by
      have eu : u.rawMap (V.s n) = Params.x ℂ n := Params.rawMap_cart k n
      rw [← RingHom.comp_apply, ← comp_rawMap, jv, comp_rawMap, RingHom.comp_apply, eu]
    rw [funext es, Seed.graph, comp_rawMap]
    rfl

lemma crit_iff {k : Type} [Field k] (x : A.S.X.pt k) :
    A.v.Critical x A.t ↔ ¬ A.f.SmoothAt x.support :=
  (not_iff_comm.mp (smoothAt_iff_not_critical (a := A.f)
    rfl x (A.v.smoothAt _) (P.t k₀ σ) (P.chart _)).symm).symm

lemma critical_range {k : Type} [Field k] {x : A.S.X.pt k}
    (h : A.v.Critical x A.t) : x ∈ Set.range A.i.hom.pt := by
  refine (Scheme.pt.mem_range_pt_iff ..).mpr (A.range_i _ (by_contra fun hn ↦ ?_))
  exact (A.crit_iff x).mp h (A.goodAt_boundary _ hn).1.smoothAt

/-! ## Slices -/

lemma pull_eqn {T : Scheme.{0}} (u : T ⟶ P k₀ σ)
    {d : T ⟶ Sp k₀} (h : u ≫ P.π k₀ σ = d)
    {q : Z ⟶ T} {b : Z ⟶ A.S.X} (sq : IsPullback b q A.f u) :
    ∃ e : (b ≫ A.p) ≫ F.X.π = q ≫ d, (pullback.lift (b ≫ A.p) q e).IsHypersurface
      (A.toSeed.equation (pullback.fst _ _) (pullback.snd _ _ ≫ u) P.s (P.t k₀ σ)) := by
  have e : (b ≫ A.p) ≫ F.X.π = q ≫ d := by
    rw [Category.assoc,A.square,sq.w_assoc,h]
  refine ⟨e, ?_⟩
  have pb : IsPullback b (pullback.lift _ _ e)
      (pullback.lift _ _ A.square) (boxMap F.X.π u h) := by
    refine .of_bot ?_ ?_ (boxPB ..)
    · rw [pullback.lift_snd,pullback.lift_snd]
      exact sq
    · apply pullback.hom_ext <;> simp [sq.w]
  simpa only [Seed.equation, Seed.rawMap_eqn, map_one, ← RingHom.comp_apply,
    ← comp_rawMap, boxMap_fst, boxMap_snd] using A.equation.pull pb

lemma pull_data {T : Scheme.{0}} {u : T ⟶ P k₀ σ} {q : Z ⟶ T} {b : Z ⟶ A.S.X}
    (sq : IsPullback b q A.f u) (hu : ∀ y, IsUnit (Sp.raw A.q (u y))) :
    q.SNC (fun j ↦ (F.D j).comap (b ≫ A.p)) ∧
    ∀ z, q.rdim z = F.r := by
  have hg (z : Z) := A.goodAt_q (b z) (by rw [← comp_apply, sq.w]; exact hu _)
  refine ⟨snc_iff.mpr (fun z ↦ ?_), fun z ↦
    ((hg z).1.smoothAt.rdim_baseChange sq).trans (hg z).2⟩
  simpa only [Scheme.IdealSheafData.comap_comp] using (hg z).1.baseChange sq

end Trial

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Cultivation

end
end
end

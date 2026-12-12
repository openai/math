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

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation

open SFT Scheme.Hom

variable (F : Farm)

abbrev FrameMap := F.X.X ⟶ PSpace (Fin (F.r+2))

variable {F}

def simplex (x : FrameMap F) : F.X.X.Raw := x.rawMap (∏ i, PSpace.X i)

def bundle (x : FrameMap F) : F.X.X.Line := x.lineMap (PSpace.O1 _ ^ (F.r+2))

open IsLocalRing

def High (F : Farm) (g : F.X.X.Raw) : Prop :=
  ∀ z, z ∉ F.U → g z ∈ maximalIdeal (F.X.X.Os z) ^ 2

abbrev AC (F : Farm) := F.A.baseChange (Sp.map (algebraMap ℚ ℂ))

def affineMap (F : Farm) : (AC F).X ⟶ F.X.X :=
  (F.A.cart _).hom ≫ (F.X.openImm F.U).hom

structure Seed (F : Farm) (σ : Type) [Fintype σ] where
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
  obtain ⟨z⟩ : Nonempty (F.A.pt ratCx) := inferInstance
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
private lemma exists_first (F : Farm) :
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

private lemma exists_frameMap (F : Farm) :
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

private lemma exists_transverse {L : F.X.X.Line} (h : L.IsVeryAmple F.X.π) :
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

theorem exists_seed (F : Farm) : ∃ (σ : Type) (_ : Fintype σ), Nonempty (Seed F σ) := by
  classical
  obtain ⟨x,fin,sur,first,high,hx⟩ := exists_frameMap F
  let L := x.lineMap (PSpace.O1 _)
  have eL : bundle x = L ^ (F.r+2) := map_pow ..
  obtain ⟨ha,w,rw',wu⟩ := hx
  obtain ⟨ι,_,s,hs,emb⟩ := isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  obtain ⟨g,rg,trans⟩ := exists_transverse (L := bundle x) (by rw [eL]; exact ha.pow (by omega))
  let wRaw : F.X.X.Raw := w
  let b : F.X.X.Raw := wRaw ^ (F.r+2)
  let wPow : F.X.X.Raw := wRaw ^ F.r
  let h (j : Option (Fin 2 → ι)) : F.X.X.Raw :=
    j.elim (simplex x) fun j ↦ (∏ k, s (j k)) * wPow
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
    let inv : F.X.X.Raw := F.X.X.rinv b
    let u := (affineMap F).rawMap (wPow * inv)
    have hu z : IsUnit (u z) := by
      refine (isUnit_rawMap ..).mpr ?_
      have wz := (wu _).mpr (affineMap_mem F z)
      have bz := (bu _).mpr (affineMap_mem F z)
      exact (wz.pow F.r).mul (.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv bz)))
    apply (renders_quadratic (hs.hasCoords.comp (affineMap F)) _ hu).of_subfamily
    exact fun j ↦ ⟨some j, by simp [u, h, mul_assoc, inv]⟩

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
    {p : X ⟶ F.X.X} {f : X ⟶ S} {q : S ⟶ Sp ℚ}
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

end OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation

module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticAlgebra
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Normal
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariant
public import OAI.NumberTheory.Transcendence.Geo.An.GeometrySpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariantDeriv
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor

/-!
# Rows of period matrices

Integrate an invariant differential after pulling back to a section
over the affine cubic. The periods computed this way are periods of
the vector extension. By reduction to elliptic integrals, each row
is an algebraic linear combination of the periods and quasi-periods.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Module Filter Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open AGp Analytic

theorem Cubic.GeoConn.assemblyStep [GeometricConn] : Cubic.GeoConn where
  conn π _ s C := GeometricConn.connected C.space π s (fun _ => Cubic.connected _)

section

variable [ExpTheory] {S : Scheme} {A : AGp S} {s : S.pt ℂ} (E : A.VecExt)

/-- A logarithm into a vector extension is holomorphic as soon as
it exponentiates and projects to the right things. -/
lemma hol_lift {l : ℂ → E.total.Lie s} {z : ℂ}
    (hp : ContinuousAt (fun t => E.p.d s (l t)) z)
    (hx : HolAt (fun t => E.total.exp s (l t)) z) :
    HolAt l z := by
  obtain ⟨c,hc,e⟩ := exp_chart (l z)
  have hz : E.total.exp s (l z) ∈ c.target := e ▸ c.map_source hc
  let g t := c.symm (E.total.exp s (l t))
  have hg : HolAt g z := (c.symm.regAt hz).comp (f := fun t => E.total.exp s (l t)) hx
  have gz : g z = l z := by dsimp only [g]; rw [← e]; exact c.left_inv hc
  obtain ⟨a,ha,f⟩ := exp_chart (E.p.d s (l z))
  have hpg : ContinuousAt (fun t => E.p.d s (g t)) z :=
    (E.p.d s).continuous_of_finiteDimensional.continuousAt.comp hg.continuousAt
  refine hg.congr ?_
  filter_upwards [hx.continuousAt.eventually (c.open_target.eventually_mem hz),
    hp.eventually (a.open_source.eventually_mem ha),
    hpg.eventually (a.open_source.eventually_mem (by dsimp only; rwa [gz]))] with t ht hp hg
  have eq : E.total.exp s (g t) = E.total.exp s (l t) :=
    (congrFun e.symm _).trans (c.right_inv ht)
  exact E.lift_unique (a.injOn hg hp (by change a _ = a _; rw [f,← pt_exp,← pt_exp,eq])) eq

end

namespace Cubic

variable {A : AGp (Sp qbar)} (C : Cubic (Sp qbar)) {z : ℂ}

def valAt (z : ℂ) : A.pt C.base →+ A.pt fiber :=
  A.map _ (C.base_eval z)

lemma valAt_add (hz : z ∈ C.punctured) {l : ℂ} (hl : l ∈ C.periods.lattice) :
    C.valAt (A := A) (z+l) = C.valAt z := map_congr (by rw [C.eval_add hz hl])

lemma valAt_pt {B : AGp (Sp qbar)} (f : A ⟶ B) (x : A.pt C.base) (z : ℂ) :
    C.valAt z (f.pt _ x) = f.pt _ (C.valAt z x) :=
  (f.naturality ..).symm

lemma eval_hol (hz : z ∈ C.punctured) :
    HolAt (fun t => Sp.pt (C.eval t).toRingHom) z := by
  apply Sp.regAt_pt_iff.mpr
  refine regAt_pi'.mpr ((C.ev_punctured hz).mono fun t ht a => holAt_of_analyticAt ?_)
  exact DifferentiableOn.analyticAt
    (fun w hw => (C.der_D a w hw).differentiableAt.differentiableWithinAt) (C.ev_punctured ht)

lemma valAt_hol (x : A.pt C.base) (hz : z ∈ C.punctured) :
    HolAt (fun t => C.valAt t x) z := by
  apply AGp.regAt_pt_iff.mpr
  simpa only [valAt,val_map,Scheme.pt.pt_hom] using
    (x.val.hom.regAt_pt _).fun_comp (C.eval_hol hz)

variable [ExpTheory] (E : A.VecExt)

/-- Log of a point lifting the uniformization, with a prescribed
projection. -/
lemma exists_log (p : E.total.pt C.base) (v : A.Lie fiber)
    (he : ∀ z ∈ C.punctured, A.exp fiber (z • v) = C.valAt z (E.p.pt C.base p)) :
    ∃ l, ∀ z ∈ C.punctured,
      E.p.d fiber (l z) = z • v ∧
      E.total.exp fiber (l z) = C.valAt z p ∧
      HolAt l z := by
  have step (z : ℂ) (hz : z ∈ C.punctured) := E.exists_lift (C.valAt z p) (z • v)
    ((he z hz).trans (C.valAt_pt E.p p z))
  choose! l h₁ h₂ using step
  refine ⟨l,fun z hz => ⟨h₁ z hz,h₂ z hz,hol_lift E ?_ ?_⟩⟩
  · exact (continuous_id'.smul continuous_const).continuousAt.congr
      ((C.ev_punctured hz).mono fun t ht => (h₁ t ht).symm)
  · exact (C.valAt_hol p hz).congr
      ((C.ev_punctured hz).mono fun t ht => (h₂ t ht).symm)

lemma polynomial_deriv (p : A.pt C.base)
      (L : Dual qbar A.ratLie) {l : ℂ → A.Lie fiber}
      (hl : ∀ z ∈ C.punctured, A.exp fiber (l z) = C.valAt z p ∧ HolAt l z) :
      ∃ f : C.ring, ∀ z ∈ C.punctured,
        HasDerivAt (fun t => extendDual fiber L (l t)) (C.eval z f) z := by
  let d := C.D.liftKaehlerDifferential
  refine ⟨d (AGp.invariant L p),fun z hz => ?_⟩
  let v : Ω[C.ring⁄qbar] →ₛₗ[(C.eval z).toRingHom] ℂ :=
    { toFun := fun a => C.eval z (d a)
      map_add' := fun _ _ => by rw [map_add,map_add]
      map_smul' := fun _ _ => by rw [map_smul,smul_eq_mul,map_mul]; rfl }
  have dl := (hl z hz).2.analyticAt.differentiableAt.hasDerivAt
  change HasDerivAt _ (v _) _
  rw [eval_invariant_exp_deriv L p _ C.base_eval v _ dl 0]
  · exact (extendDual fiber L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z dl
  · exact (C.ev_punctured hz).mono fun t ht => by rw [zero_add]; exact (hl t ht).1.symm
  · intro a
    change HasDerivAt _ (C.eval z (C.D.liftKaehlerDifferential _)) z
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact C.der_D a z hz

variable {τ : ℍ} {w : ℂ}

/-- Quasi-period jumps of a logarithm. -/
lemma jumps (h : C.Pattern fiber τ w)
    (p : A.pt C.base) (L : Dual qbar A.ratLie) (l : ℂ → A.Lie fiber)
    (hl : ∀ z ∈ C.punctured, A.exp fiber (l z) = C.valAt z p ∧ HolAt l z)
    (hz : z ∈ C.punctured) :
    ∃ a b : qbar,
      extendDual fiber L (l (z + w) - l z) = a * w + b * (eta τ / w) ∧
      extendDual fiber L (l (z + τ*w) - l z) =
        a * (τ * w) + b * (τ * (eta τ / w) - tatePeriod / w) := by
  obtain ⟨f,df⟩ := C.polynomial_deriv p L hl
  obtain ⟨F,a,b,dF⟩ := primitives h f
  have d (t) (ht : t ∈ C.punctured) :
      HasDerivAt (fun t => extendDual fiber L (l t) - F t) 0 t :=
    by simpa only [sub_self] using! (df t ht).sub (dF t ht).1
  have step {c} (hc : c ∈ C.periods.lattice) :
      extendDual fiber L (l (z+c) - l z) = F (z+c) - F z := by
    rw [map_sub,sub_eq_sub_iff_sub_eq_sub]
    exact C.punctured_open.is_const_of_deriv_eq_zero C.preconn
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) (fun t ht => (d t ht).deriv)
      (C.add_off hz hc) hz
  exact ⟨a,b, (step (horiz_mem h)).trans (dF z hz).2.1,
    (step (vert_mem h)).trans (dF z hz).2.2⟩

variable (d : C.Law) (i : d.group ≅ A)

/-- Uniformizing tangent vector, transported to A. -/
def tangent : A.ratLie := i.hom.d _ (d.v _)

omit [ExpTheory] in
lemma tangent_ne : C.tangent d i ≠ 0 :=
  (dEquiv i _).map_ne_zero_iff.mpr (d.v_ne _)

lemma ring_point_transported :
    ∃ x : A.pt C.base, ∀ z ∈ C.punctured,
      A.exp fiber (z • A.extend fiber (C.tangent d i)) = C.valAt z x := by
  obtain ⟨x,hx⟩ := C.ring_point d
  refine ⟨i.hom.pt _ x,fun z hz => ?_⟩
  rw [valAt_pt,tangent,← d_extend, ← map_smul, ← pt_exp, C.extend_v, d.exp_v,
    ← hx z hz]
  rfl

lemma tangent_std (h : C.Pattern fiber τ w) :
    ∃ p : Std A fiber τ, p.e 1 = w • A.extend fiber (C.tangent d i) := by
  obtain ⟨p,e⟩ := d.std h
  refine ⟨p.transferIso i,?_⟩
  change i.hom.d fiber (p.e 1) = _
  rw [e,map_smul,tangent,← d_extend,C.extend_v]

/-- Period pair of a vector extension, with quasi-period formulas. -/
lemma lifted (h : C.Pattern fiber τ w)
    (p : Std A fiber τ)
    (hp : p.e 1 = w • A.extend fiber (C.tangent d i)) :
    ∃ m n : E.total.Lie fiber,
      m ∈ E.total.lattice fiber ∧ E.p.d fiber m = p.e 1 ∧
      n ∈ E.total.lattice fiber ∧ E.p.d fiber n = p.e τ ∧
      ∀ L, ∃ a b : qbar,
        extendDual fiber L m = a * w + b * (eta τ / w) ∧
        extendDual fiber L n = a * (τ * w) + b * (τ * (eta τ / w) - tatePeriod / w) := by
  obtain ⟨x,hx⟩ := C.ring_point_transported d i
  obtain ⟨y,rfl⟩ := E.surj C.base x
  obtain ⟨l,hl⟩ := C.exists_log E y _ hx
  obtain ⟨z,hz⟩ := C.punctured_nonempty
  have step {c} (hc : c ∈ C.periods.lattice) :
      l (z+c) - l z ∈ E.total.lattice fiber ∧
      E.p.d fiber (l (z+c) - l z) = c • A.extend fiber (C.tangent d i) := by
    obtain ⟨e,f,_⟩ := hl _ (C.add_off hz hc)
    rw [mem_lattice,map_sub,map_sub,e,f,(hl z hz).1,(hl z hz).2.1,C.valAt_add hz hc]
    simp [add_smul]
  rw [p.e_eq τ,hp,← mul_smul]
  exact ⟨_,_,(step (horiz_mem h)).1,(step (horiz_mem h)).2,
    (step (vert_mem h)).1,(step (vert_mem h)).2,
    fun L => C.jumps h y L l (fun z hz => (hl z hz).2) hz⟩

end Cubic

namespace Std

variable [ExpTheory] {A : AGp (Sp qbar)} {τ : ℍ}

lemma spanned (p : Std A fiber τ) (E : A.VecExt)
    {m n : E.total.Lie fiber}
    (hm : m ∈ E.total.lattice fiber) (em : E.p.d fiber m = p.e 1)
    (hn : n ∈ E.total.lattice fiber) (en : E.p.d fiber n = p.e τ)
    {u : E.total.Lie fiber} (hu : u ∈ E.total.latticeQ fiber) :
    ∃ a b : ℚ, u = a • m + b • n := by
  obtain ⟨z,hz⟩ := p.e.surjective (E.p.d fiber u)
  obtain ⟨b,a,rfl⟩ := (p.memQ z).mp
    (hz.symm ▸ (E.p.dQ fiber ⟨u,hu⟩).property)
  have h := (E.bijective_dQ fiber).1
  refine ⟨a,b,congrArg Subtype.val (h (a₁ := ⟨u,hu⟩)
    (a₂ := a • (⟨m,lattice_le_latticeQ hm⟩ : E.total.latticeQ fiber) +
      b • (⟨n,lattice_le_latticeQ hn⟩ : E.total.latticeQ fiber)) (Subtype.ext ?_))⟩
  change E.p.d fiber u = E.p.d fiber (a • m + b • n)
  rw [map_add,map_rat_smul,map_rat_smul,em,en,← map_rat_smul, ← map_rat_smul,
    ← map_add, ← hz]
  simp [Rat.smul_def,add_comm]

end Std

open Matrix Groups

variable {A : AGp (Sp qbar)}

lemma extendDual_coord {I : Type} (b : Basis I qbar A.ratLie) (i : I) :
    extendDual fiber (b.coord i) = (extendBasis fiber b).coord i :=
  LinearMap.ext_on_range (A.span_extend fiber) (fun v => by
    rw [extendDual_extend]; exact (repr_extend b v i).symm)

namespace NormalPeriod

variable {I : Type} [DecidableEq I] [Fintype I]

lemma column (f : A.Frame I) {X : HSys I} (h : f.Model X) (j : I) :
    ∃ u ∈ f.E.total.latticeQ fiber, ∀ i, extendDual fiber (f.D.coord i) u = X.P.val i j := by
  refine ⟨_, h.mem (Pi.single j 1), fun i => ?_⟩
  rw [extendDual_coord]
  change ((extendBasis fiber f.D).equivFun
    ((extendBasis fiber f.D).equivFun.symm _)) i = _
  rw [LinearEquiv.apply_symm_apply]
  simp [mulVec,dotProduct, Pi.single_apply,apply_ite]

lemma matrix_shape [ExpTheory] {τ : ℍ} (w u : ℂ)
    (p : Std A fiber τ)
    (f : A.Frame I) {X : HSys I} (h : f.Model X)
    {m n : f.E.total.Lie fiber}
    (hm : m ∈ f.E.total.lattice fiber) (em : f.E.p.d fiber m = p.e 1)
    (hn : n ∈ f.E.total.lattice fiber) (en : f.E.p.d fiber n = p.e τ)
    (rows : ∀ L, ∃ a b : qbar,
      extendDual fiber L m = a * w + b * u ∧
      extendDual fiber L n = a * (τ * w) + b * (τ * u - tatePeriod / w)) :
    ∃ (L : Matrix I (Fin 2) ℂ) (R : Matrix (Fin 2) I ℂ),
      (∀ i j, L i j ∈ qbar) ∧ (∀ i j, R i j ∈ qbar) ∧
      X.P.val = L * standard τ w u * R := by
  choose a b hab using fun i => rows (f.D.coord i)
  choose v hv eq using column f h
  choose c d cd using fun j => p.spanned f.E hm em hn en (hv j)
  refine ⟨of (fun i => ![(a i : ℂ), (b i : ℂ)]),
    of (fun i j => ![(c j : ℂ), (d j : ℂ)] i),?_,?_,?_⟩
  · intro i j
    fin_cases j
    · exact (a i).prop
    · exact (b i).prop
  · intro i j
    fin_cases i
    · exact SubfieldClass.ratCast_mem qbar (c j)
    · exact SubfieldClass.ratCast_mem qbar (d j)
  · ext i j
    rw [← eq j i,cd,map_add,map_rat_smul,map_rat_smul,(hab i).1,(hab i).2]
    simp [standard,mul_apply,Fin.sum_univ_two,Rat.smul_def]
    ring

end NormalPeriod

theorem NormalTheory.assemblyStep
    [ExpTheory] [HomTheory] [ExtendContinuous] [Cubic.GeoConn] :
    NormalTheory where
  normal {A} ha hn τ he := by
    obtain ⟨C,d,i,w,h⟩ := ha.model he
    obtain ⟨p,hp⟩ := C.tangent_std d i h
    obtain ⟨ne,ne'⟩ := noncm_nonvanishing ha hn he
    refine ⟨{
      v := C.tangent d i
      v_ne_zero := C.tangent_ne d i
      w := w
      u := eta τ / w
      w_ne_zero := h.ne
      horiz := hp ▸ p.horiz
      vert := by rw [mul_smul, ← hp, ← p.e_eq]; exact p.vert
      deriv := deriv_normal h ne ne'
      normal := ?_
    }⟩
    rintro X ⟨f,hf⟩
    obtain ⟨m,n,hm,em,hn,en,r⟩ := C.lifted f.E d i h p hp
    exact NormalPeriod.matrix_shape _ _ p f hf hm em hn en r

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSDisk
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Cone
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Vanishing of infinitesimal variation for an individual class

A refinement of `MumfordTate.H.IVHS`. If v at the center lies in F^p and the
moving linear equations for F^p still kill v to first order, its leading
form-cohomology class lifts to absolute-family forms restricted to the
fiber. This file is adapted from and reuses code of that proof.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Line

open AlgebraicGeometry CategoryTheory Function MumfordTate.H IVHS

/-! ## Leading term of a filtered class -/

section
variable {S : Site} (X : CxSh S) (p n : ℤ)

def lead :
    (Roof.F X p).Rsections.H n →+ (X.term p).H (n-p) :=
  ((X.term p).shiftEquiv (sub_add_cancel n p)).toAddMonoidHom.comp
    ((CxSh.cut.proj X p).rg.H n)

lemma lead_surj (s : Roof.Strict X) : Surjective (lead X p n) :=
  ((X.term p).shiftEquiv _).surjective.comp (s.surjective p n)

lemma lead_apply (x) : lead X p n x = (X.term p).shiftEquiv (sub_add_cancel n p)
    ((CxSh.cut.proj X p).rg.H n x) := rfl

lemma lead_zero (s : Roof.Strict X) (x) :
    lead X p n x = 0 ↔ Roof.inc X p n x ∈ Set.range (Roof.inc X (p+1) n) := by
  rw [lead_apply, map_eq_zero_iff _ (AddEquiv.injective _),
    (CxSh.cut.shortExact X (i := p) rfl).rg.exact_mid]
  refine exists_congr fun y => ?_
  rw [← (s p n).eq_iff, Roof.inc_inclusion]

lemma lead_smul [X.Scalar ℂ] (a : ℂ) (x) :
    lead X p n (a • x) = a • lead X p n x := by
  simp only [lead_apply]
  rw [CxSh.cut.linear_proj.rg.H_smul, AbSh.shiftEquiv_smul]

end

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

section
open DiffSpace

/-- The leading-term map in the differential-space presentation of filtered cohomology. -/
def gradedMap (D : DiffSpace) (p n : ℤ) :
    ((derivedF p).obj D).H n →+ (D.diff.piece p).H (n-p) :=
  lead D.cdga.cx p n

private lemma strict_derived (D : DiffSpace)
    (s : ∀ p n, Injective (((incF p).obj D).H n)) : Roof.Strict D.cdga.cx := s

private lemma gradedMap_surj (D : DiffSpace) (s : ∀ p n, Injective (((incF p).obj D).H n))
    (p n : ℤ) : Surjective (gradedMap D p n) :=
  lead_surj D.cdga.cx p n (strict_derived D s)

private lemma gradedMap_zero (D : DiffSpace) (s : ∀ p n, Injective (((incF p).obj D).H n))
    (p n : ℤ) (x) :
    gradedMap D p n x = 0 ↔ ((incF p).obj D).H n x ∈ Set.range (((incF (p+1)).obj D).H n) :=
  lead_zero D.cdga.cx p n (strict_derived D s) x

lemma lead_space (X : DiffSpace) (s : X.Scalar ℂ) (v) (e : s.val = v) (p n) :
    letI := (derivedF p).scalar s
    letI := (X.diff.piece p).scalar v
    ∀ (a : ℂ) (x : ((derivedF p).obj X).H n),
      gradedMap X p n (a • x) = a • gradedMap X p n x := by
  subst v
  let := s.constMap.scalar
  exact lead_smul X.cdga.cx p n

end

open scoped Cone

abbrev cx (Y : SchFT ℂ) := (lg Y).space.cdga.cx

def front (Y : SchFT ℂ) (p n : ℤ) :
    Cut p Y n →ₗ[ℂ] (forms Y p).H (n-p) :=
  { gradedMap (lg Y).space p n with
    map_smul' :=
      lead_space (lg Y).space ((lg Y).spaceScalar (LogSch.spScalars ℂ))
        Y.π.spSections
        ((Y.π.comp_spSections (𝟙 _)).symm.trans (by rw [Category.comp_id]))
        p n }

lemma front_surj {Y : SchFT ℂ} (h : Strict Y) (p n) : Surjective (front Y p n) :=
  gradedMap_surj (lg Y).space h p n

lemma front_zero {Y : SchFT ℂ} (h : Strict Y) (p n x) :
    front Y p n x = 0 ↔ inc p Y n x ∈ imageF (p+1) Y n :=
  gradedMap_zero (lg Y).space h p n x

/-! ## Lifting criterion -/

section
open Roof

variable {S T : Site}
  {A B : CDGASh S} {D : A.JetData B}
  {g : D.Good} {p n : ℤ}
  {t : (Roof.F B.cx (p-1)).Hom (Roof.F B.cx (p-1))}
  {C : CxSh T} {f : B.cx.Arrow C} {E : AbSh T}
  {d : B.cx.Rsections.H n → B.cx.Rsections.H n}
  {res : E.Hom (C.term p)}

lemma roofLift (r : Restricts g p t f res)
    (h : Graph g d)
    (s : Roof.Strict C)
    (surj : Surjective ((cutMap f p).rg.H n))
    (ker : ∀ x, (cutMap f (p-1)).rg.H n x = 0 →
      x ∈ Set.range (t.rg.H n))
    (b)
    (vanish : f.rg.H n (d (Roof.inc B.cx p n b)) ∈ Set.range (Roof.inc C p n)) :
    lead C p n ((cutMap f p).rg.H n b) ∈ Set.range (res.H (n-p)) := by
  obtain ⟨j, rfl⟩ := ((qiso g p h.regular).rg n).surjective b
  obtain ⟨c', hc⟩ := vanish
  obtain ⟨x, rfl⟩ := surj c'
  obtain ⟨y, hy⟩ := ker ((v g p).rg.H n j - (down B.cx p).rg.H n x) (by
    apply s
    rw [map_zero, inc_cutMap, map_sub, inc_down,
      ← h.filtered, map_sub, ← hc, inc_cutMap, sub_self])

  obtain ⟨w, hw⟩ := r.lift (sub_eq_iff_eq_add'.mp hy.symm)
  rw [lead_apply, ← hw, res.shiftEquiv]
  exact ⟨_, rfl⟩

end

section
attribute [local irreducible]
  AbSh.Hom.H

section
open DiffSpace
variable {B C : DiffSpace} {A : DiffSh B.pl.log}
  {D : A.cdga.JetData B.cdga} (g : D.Good) {K : Type} [CommRing K]

private lemma lift_gradedMap (π : A.Allows B.diff (.id _))
    (hπ : ∀ x, (D.stalk x).π = (π x).map)
    (s : B.Scalar K) (t : K) (f : C ⟶ B)
    (zero : f.arrow.toMap.ring.sections (s.val t) = 0)
    (p n : ℤ) (d : (derived.obj B).H n → (derived.obj B).H n)
    (h : Roof.Graph g (n := n) d)
    (strict : ∀ q i, Injective (((incF q).obj C).H i))
    (surj : Surjective (((derivedF p).map f).H n))
    (ker : letI := (derivedF (p-1)).scalar s
        ∀ x, ((derivedF (p-1)).map f).H n x = 0 →
          x ∈ Set.range ((((derivedF (p-1)).obj B).smulMap t).H n))
    (x : ((derivedF p).obj B).H n)
    (vanish : (derived.map f).H n (d (((incF p).obj B).H n x)) ∈
      Set.range (((incF p).obj C).H n)) :
    gradedMap C p n (((derivedF p).map f).H n x) ∈
      Set.range (((Conn.compAllows π f).pieceMap p).fromPull.ab.H (n-p)) := by
  refine roofLift (Conn.restricts g π hπ s t f zero p)
    h (strict_derived C strict) surj ?_ x vanish
  rw [Conn.times_rg]
  exact ker

end

variable {P : Param} {X : SchFT P.R} {Y : SchFT ℂ} (c : FiberMap P.good_zero Y X)

lemma lift (sm : Smooth X.π) (p n : ℤ)
    (s : Strict Y)
    (surj : Surjective (Cut.sp p c n))
    (ker : ∀ x, Cut.sp (p-1) c n x = 0 → ∃ y, P.t • y = x)
    (x) (vanish : Full.sp c n (Conn.conn P X n (inc p X n x)) ∈ imageF p Y n) :
    front Y p n (Cut.sp p c n x) ∈ Set.range ((restrict (Param.incl c) p).ab.H (n-p)) := by
  let L (A : DiffSh (lg X).total.log) :=
    ∃ h : A.Allows (lg Y).diff (lgMap c).hom.log,
      front Y p n (Cut.sp p c n x) ∈ Set.range ((h.pieceMap p).fromPull.ab.H (n-p))
  suffices L ((lg X).absDiff P.proj) by
    rw [Conn.abs_eq] at this
    exact this.choose_spec

  refine ⟨Conn.compAllows Conn.rel (lgMap c).space, ?_⟩
  exact lift_gradedMap ((Conn.tr sm).regular.good Conn.pt) Conn.rel (fun _ => rfl)
    (Conn.s P X) P.t (lgMap c).space (Conn.zero c) p n (Conn.conn P X n)
    (Conn.graph sm n) s surj ker x vanish

end

/-! ## Leading term on Betti classes -/

abbrev φ : SingleFil := fun Y n => (Cell.single Y).F (.id ℂ) n

open Geo LogFam DiffSpace

attribute [local irreducible]
  derived derivedF incF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Cx.Hom.H Cell.coh

variable [HodgeComparison]

section
variable (Y : SchFT ℂ) (sm : Smooth Y.π) (pr : IsProjective Y.π)
include sm pr

lemma base : BaseHodge φ period Y := by
  refine ⟨fun p n => Cell.injective_Ninc (.id ℂ) n p Y, period_bijective sm, ?_⟩
  intro p n x
  obtain ⟨x, rfl⟩ := (Full.single Y n).surjective x
  rw [period_apply, LinearEquiv.symm_apply_apply, Cell.period_mem_F_iff,
    Cell.projective_mem_FD (.id ℂ), Cell.singleD_fromN]
  exact exists_congr fun _ => (qiso_dRunit (.id ℂ) Y n).injective.eq_iff

attribute [local irreducible] IVHS.M period inc front

omit sm pr in
def cutEq (sm : Smooth Y.π) (pr : IsProjective Y.π) (p n) :
    Cut p Y n ≃ₗ[ℂ] φ Y n p :=
  let b := base Y sm pr
  LinearEquiv.ofBijective
    ((period Y n ∘ₗ inc p Y n).codRestrict _ (fun x => (b.mem ..).mpr ⟨x,rfl⟩))
    ⟨fun _ _ h => b.strict p n ((b.bijective n).1 (congrArg Subtype.val h)), by
      rintro ⟨v,hv⟩
      obtain ⟨x,rfl⟩ := (b.bijective n).2 v
      obtain ⟨y,rfl⟩ := (b.mem ..).mp hv
      exact ⟨y,rfl⟩⟩

lemma cutEq_apply (p n x) :
    (cutEq Y sm pr p n x).val = period Y n (inc p Y n x) := rfl

omit sm pr in
def edge (sm : Smooth Y.π) (pr : IsProjective Y.π) (p n : ℤ) :
    φ Y n p →ₗ[ℂ] (forms Y p).H (n-p) :=
  front Y p n ∘ₗ (cutEq Y sm pr p n).symm.toLinearMap

theorem surjective_edge (p n) : Surjective (edge Y sm pr p n) :=
  (front_surj (base Y sm pr).strict p n).comp
    (cutEq Y sm pr p n).symm.surjective

lemma edge_cutEq (p n x) :
    edge Y sm pr p n (cutEq Y sm pr p n x) = front Y p n x := by
  simp [edge]

theorem edge_zero (p n x) :
    edge Y sm pr p n x = 0 ↔ x.val ∈ φ Y n (p+1) := by
  obtain ⟨x, rfl⟩ := (cutEq Y sm pr p n).surjective x
  have b := base Y sm pr
  rw [cutEq_apply, b.mem, edge_cutEq, front_zero b.strict]

end

attribute [local irreducible] IVHS.M period inc front cutEq edge Conn.conn IVHS.M.sp

/-! ## Analytic test -/

open VHS Filter Topology

variable {P : Param} {X : SchFT P.R} {n : ℤ} {U : Set ℂ}
  {h : ∀ z ∈ U, P.Good z}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {b : V →ₗ[ℂ] (Cell.single X).probeB (P.probe U h) ℂ n}
  {F : ℂ → Fil V}
  (nb : U ∈ 𝓝 (0 : ℂ))
  {Y : SchFT ℂ} {c : FiberMap P.good_zero Y X}
  (m : Marked φ h b (F 0) (mem_of_mem_nhds nb) c)
  (near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ hz : z ∈ U, ∃ (Y' : SchFT ℂ)
    (c' : FiberMap (h z hz) Y' X), Marked φ h b (F z) hz c')

omit [HodgeComparison] in
include near in
lemma extending {d} (g : Good φ period (P := P) (X := X) d)
    (p) {x} (hx : x ∈ imageF p X n) :
    ∃ v : ℂ → V, v 0 = g.eval m x ∧ (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ F z p) ∧
      HasDerivAt v (g.eval m (d n x)) 0 := by
  classical
  have := g.full.finite n
  have := g.free n
  let e := Module.finBasis P.R (Full X n)

  obtain ⟨f,e0,hf⟩ :
      ∃ f : ℂ → Full X n → V, f 0 = g.eval m ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.Allowed b F z (f z) := by
    refine ⟨fun z => if z = 0 then g.eval m else
      if h : ∃ f, g.Allowed b F z f then h.choose else g.eval m, ite_eq_left rfl, ?_⟩
    filter_upwards [nb, near] with z hz hz'
    split
    · subst z; exact ⟨hz,Y,c,m,rfl⟩
    obtain ⟨Y',c',m'⟩ := hz' hz
    have ex : ∃ f, g.Allowed b F z f := ⟨_,hz,Y',c',m',rfl⟩
    rw [dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨fun z => f z x, congrFun e0 x, ?_, ?_⟩
  · filter_upwards [hf] with z hz'
    obtain ⟨hz,Y',c',m',eq⟩ := hz'
    exact ((g.realizes m' p).mem _).mpr ⟨x,hx,congrFun eq.symm x⟩
  rw [← e0]
  refine (section_deriv (g.diff.leibniz n) f e ?_ ?_ x).2
  · filter_upwards [hf] with z hz'
    obtain ⟨hz,Y',c',m',eq⟩ := hz'
    rw [P.σ_of_good (h z hz), eq]
    exact g.bc m'
  · intro v
    obtain ⟨a, ha, hd, hv⟩ := g.disk.solve n nb h (b v) e
    refine ⟨a, ha, ?_, ?_⟩
    · filter_upwards [hv, hf] with z hz' ok
      obtain ⟨hz,Y',c',m',eq⟩ := ok
      rw [eq]
      unfold Good.eval
      simp only [← map_smul (g.ident m'), ← map_sum]
      apply m'.bijective.injective
      exact (g.ident_spec m' _).trans (hz' hz c')
    · have expand (x : Full X n) : g.eval m x =
          ∑ i, P.ev 0 P.good_zero (e.repr x i) • g.eval m (e i) := by
        conv => lhs; rw [← e.sum_repr x]
        simp only [Good.eval, map_sum, LinearMap.map_smulₛₗ, map_smul]
      rw [e0, Finset.sum_add_distrib, add_comm]
      simp_rw [expand (d n _), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      simp_rw [mul_comm (a _ 0), ← Finset.sum_smul]
      rw [← add_smul, hd, zero_smul]

variable [DiskTheorem] [EvalFacts]

lemma good (sm : Smooth X.π) (pr : IsProjective X.π) :
    Good φ period (Conn.conn P X) := by
  refine ⟨?_, base_change .all sm pr, fun p => base_change (.cut p) sm pr,
    Conn.differential sm, Conn.disk sm pr⟩
  intro z gz Z a
  exact base Z (MorphismProperty.of_isPullback a.pb sm) (pr.of_isPullback a.pb)

include m near in
theorem test
    (sm : Smooth X.π) (pr : IsProjective X.π)
    (smY : Smooth Y.π) (prY : IsProjective Y.π)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (p : ℤ) {L : ℂ → V →L[ℂ] W} {L' : V →L[ℂ] W}
    (der : HasDerivAt L L' 0)
    (ker : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ v, L z v = 0 ↔ v ∈ F z p)
    (x : φ Y n p) (u : V)
    (mark : evalFiber h (mem_of_mem_nhds nb) c (b u) = x.val)
    (zero : L' u = 0) :
    edge Y smY prY p n x ∈ Set.range ((restrict (Param.incl c) p).H (n-p)) := by
  have g := good sm pr
  have surj := ((g.cut p).sp (g.free_cut p) c n).surjective
      (fun z => ⟨_, P.ev_const 0 P.good_zero z⟩)
  obtain ⟨y,rfl⟩ := (cutEq Y smY prY p n).surjective x
  obtain ⟨z,rfl⟩ := surj y

  rw [cutEq_apply, inc_sp] at mark
  have uz : u = g.eval m (inc p X n z) :=
    m.bijective.1 (mark.trans (g.ident_spec m _).symm)
  rw [edge_cutEq]
  refine lift c sm p n (g.hodge c).strict surj ?_ z ?_
  · intro w hw
    simpa only [Param.delta, map_zero, sub_zero] using (g.cut (p-1)).divisible c n w hw
  obtain ⟨v,v₀,vF,vd⟩ := extending nb m near g p (x := inc p X n z) ⟨z,rfl⟩
  apply (g.ident_mem m p _).mp
  apply (ker.self_of_nhds _).mp
  have eq := (der.clm_apply vd).unique ((hasDerivAt_const (0 : ℂ) (0 : W)).congr_of_eventuallyEq
    ((vF.and ker).mono fun s h => (h.2 _).mpr h.1))
  rw [v₀, ← uz, zero, zero_add] at eq
  exact eq

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Line

module

public import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Generic

/-!
# Sun — patches and stripes for F
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module

variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

section

variable {R : Type} [CommRing R] {V W : Submodule R (n → R)}

lemma stripe_summand [IsPrincipalIdealRing R] [IsDomain R] (hw : IsCompl V W) :
    ∃ S : Stripe R n, S.inc.mulVecLin.range = V := by
  have : Free R V := free_of_finite_type_torsion_free'
  let b := (finBasis R V).equivFun
  let g := V.subtype.comp b.symm.toLinearMap
  let f := b.toLinearMap.comp (V.projectionOnto W hw)
  have e : LinearMap.toMatrix' f * LinearMap.toMatrix' g = 1 := by
    rw [ext_iff_mulVec]
    simp [f,g, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  refine ⟨⟨_,_,_,e⟩, ?_⟩
  change (LinearMap.toMatrix' g).mulVecLin.range = V
  ext x
  simp [LinearMap.mem_range, LinearMap.toMatrix'_mulVec, g]
  constructor
  · rintro ⟨y,rfl⟩
    exact (b.symm y).property
  · exact fun hx ↦ ⟨b ⟨x,hx⟩, by rw [LinearEquiv.symm_apply_apply]⟩

omit [DecidableEq n] in
lemma Stripe.span_value (S : Stripe R n) (τ : R →+* ℂ) :
    Submodule.span ℂ ((τ ∘ ·) '' (S.inc.mulVecLin.range : Set _)) = S.val τ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨τ ∘ x, funext fun i ↦ (τ.map_mulVec S.inc x i).symm⟩
  · rw [val, range_mulVecLin]
    refine Submodule.span_mono ?_
    rintro _ ⟨j,rfl⟩
    refine ⟨S.inc.col j, ?_,rfl⟩
    rw [range_mulVecLin]
    exact Submodule.subset_span ⟨_,rfl⟩

end

lemma stripe_F [ArchTateTheory] (h : F.HasFiltration op) (e : F.Frame n) (a p : ℤ) :
    ∃ S : Stripe F.R n, ∀ ρ A, Fiber e a ρ A → S.val ρ = filtration A p := by
  obtain ⟨V,_,_,_,compl,hV,_⟩ := h
  obtain ⟨W,hW⟩ := compl (p+a)
  have := Loc.domain F.nonzero
  have := Loc.principal F.nonzero
  obtain ⟨S,hS⟩ := stripe_summand (hW.map (Submodule.orderIsoMapComap e.equivFun))
  refine ⟨S, ?_⟩
  rintro ρ _ ⟨Y,c,r,er,rfl⟩
  let f := spec (singleFiber c) d
  have ef (x) : r.d.equivFun (f x) = ρ ∘ e.equivFun x := by
    obtain ⟨y,rfl⟩ := e.equivFun.symm.surjective x
    rw [LinearEquiv.apply_symm_apply, ← r.d.equivFun.symm.injective.eq_iff,
      LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply, Basis.equivFun_symm_apply]
    simp only [map_sum, map_smulₛₗ, show ∀ i, f (e i) = r.d i from er, Function.comp_apply]
  rw [filtration, ← dRSub_eq_glSub, ← FdR, sky,
    (archTate_tateAction _).tateTwist_FdR, Frames.arch_FdR, vecSpan_id,
    Frames.FD, ← Submodule.map_equiv_eq_comap_symm, hV _ ρ Y c, Submodule.map_span,
    ← Stripe.span_value, hS]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,ef x⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(ef x).symm⟩

/-! ## Sunlit patches -/

structure Sun (e : F.Frame n) (a : ℤ) (σ : qbar →+* ℂ) (U : Set ℂ) where
  opn : IsOpen U
  conn : IsConnected U
  ev : ℂ → (F.R →+* ℂ)
  spec : ∀ z ∈ U, Eval F.D σ z (ev z)
  X : ℂ → Sky n
  fiber : ∀ z ∈ U, Fiber e a (ev z) (X z)
  W : ℤ → Sub n
  weight : ∀ z ∈ U, ∀ w, (X z).W id w = W w
  analytic : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ (X z).P.val i j) U

variable {U : Set ℂ} {σ : qbar →+* ℂ}

lemma Sun.analytic_ev (s : Sun e a σ U) (x : F.R) :
    AnalyticOnNhd ℂ (fun z ↦ s.ev z x) U := by
  obtain ⟨f,an,eq⟩ := analytic_loc σ x
  exact (an.mono (fun z hz ↦ (s.spec z hz).mem)).congr s.opn (fun z hz ↦ eq z _ (s.spec z hz))

section
variable [ArchTateTheory]
variable {p : F.Probe σ U} {P : Pack n} {L : Law n}

lemma probe_W (stable : p.Stable) (e : F.Frame n) (a : ℤ) (b : Basis n ℚ p.Total) (w : ℤ) :
    ∃ W : Sub n, ∀ z A, ProbeFiber e a p b z A → A.W id w = W := by
  obtain ⟨V,hV⟩ := stable.weight (w + 2*a)
  refine ⟨vecSpan (algebraMap ℚ ℂ) (V.comap b.equivFun.symm.toLinearMap), ?_⟩
  rintro z _ ⟨Y,c,r,_,hb,rfl⟩
  rw [sky, (archTate_tateAction _).tateTwist_W, Frames.arch_W, ← Frames.vecSpan_WQ]
  congr 1
  ext x
  have e : p.res z c (b.equivFun.symm x) = r.b.equivFun.symm x := by
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul, hb]
  have := hV z c (b.equivFun.symm x)
  rw [e] at this
  exact this

lemma sunrise (stable : p.Stable) (chart : p.Charts e P L) (a : ℤ)
    (b : Basis n ℚ p.Total) (ho : IsOpen U) (hc : IsConnected U) :
    ∃ s : Sun e a σ U,
      (∀ z : U, s.ev z = p.eval z ∧
        ∀ A, ProbeFiber e a p b z A → (s.X z).P = A.P) ∧
      ∃ (c : ℂˣ) (f : ℂ → GL n ℂ), ∀ z ∈ U,
        (s.X z).P = c • f z ∧ L.Chart P σ z f := by
  classical
  obtain ⟨f,ch,per⟩ := chart.2 b
  let c := (tatePeriodUnit ^ a) * (tatePeriodUnit ^ d)⁻¹
  have eq (z : U) (A) (hA : ProbeFiber e a p b z A) : A.P = c • f z := by
    obtain ⟨Y,q,r,ed,eb,rfl⟩ := hA
    obtain ⟨r',ed',eb',hr⟩ := per z q
    obtain rfl : r = r' := Frames.ext
      (DFunLike.ext _ _ fun i ↦ (eb i).symm.trans (eb' i))
      (DFunLike.ext _ _ fun i ↦ (ed i).symm.trans (ed' i))
    have fz : f z = (tatePeriodUnit ^ d) • r.period := Units.ext hr
    rw [sky, tateTwist_P, Frames.arch_P, gl1_archTate_P, fz, ← mul_smul]
    unfold c
    rw [inv_mul_cancel_right]
  have ex (z : U) : ∃ A, ProbeFiber e a p b z A ∧ Fiber e a (p.eval z) A := by
    obtain ⟨r,ed,eb,_⟩ := per z (F.space.cart _)
    exact ⟨_,⟨_,_,r,ed,eb,rfl⟩,_,_,r,ed,rfl⟩
  choose A hA fib using ex
  choose W hW using probe_W stable e a b
  let u (z : ℂ) : U := if h : z ∈ U then ⟨z,h⟩ else ⟨_, hc.nonempty.choose_spec⟩
  have mem (z : U) : u z = z := dite_eq_left z.property
  let X := A ∘ u
  have eX (z : U) : (X z).P = c • f z := by
    unfold X
    rw [Function.comp_apply, mem]
    exact eq z _ (hA z)
  have an (i j) : AnalyticOnNhd ℂ (fun z ↦ (X z).P.val i j) U := by
    have : AnalyticOnNhd ℂ (fun z ↦ c.val * (f z).val i j) U :=
      fun z hz ↦ analyticAt_const.mul ((ch ⟨z,hz⟩).analytic i j)
    refine this.congr ho (fun z hz ↦ ?_)
    rw [show (X z).P = _ from eX ⟨z,hz⟩]
    rfl
  exact ⟨{
    opn := ho
    conn := hc
    ev := fun z ↦ p.eval (u z)
    spec := fun z hz ↦ by simpa [u,hz] using p.eval_spec ⟨z,hz⟩
    X := X
    fiber := fun z _ ↦ fib (u z)
    W := W
    weight := fun z _ w ↦ hW w _ _ (hA (u z))
    analytic := an
  }, fun z ↦ ⟨congrArg _ (mem z),
    fun B hB ↦ (eX z).trans (eq z _ hB).symm⟩,
    c,f,fun z hz ↦ ⟨eX ⟨z,hz⟩,ch ⟨z,hz⟩⟩⟩

end

structure Dawn (op : AddMonoid.End F.DR) (e : F.Frame n) (a : ℤ) : Prop where
  framed : F.Framed
  filtration : F.HasFiltration op
  katz : ∃ w, F.Katz w op
  patch : ∀ σ, ∀ z ∈ Domain F.D σ, ∃ (U : Set ℂ) (_ : z ∈ U) (s : Sun e a σ U)
    (L : Law n) (_ : F.Equation op e L)
    (P : Pack n) (c : ℂˣ) (f : ℂ → GL n ℂ), ∀ t ∈ U,
      (s.X t).P = c • f t ∧ L.Chart P σ t f

lemma dawn [ArchTateTheory] (h : Joint.Varies F op ∨ F.Verified op) (e : F.Frame n) (a : ℤ) :
    Dawn op e a := by
  have hf := h.elim Joint.Varies.framed Family.Verified.framed
  refine ⟨hf, h.elim Joint.Varies.filtration Family.Verified.filtration,
    h.elim Joint.Varies.katz Family.Verified.katz, ?_⟩
  intro σ z hz
  obtain ⟨P,hP⟩ := hf.reading e
  obtain ⟨L,hL,r,hr,p,st,ch⟩ :
      ∃ (L : Law n) (_ : F.Equation op e L) (r : ℝ) (_ : 0 < r)
        (p : F.Probe σ (Metric.ball z r)), p.Stable ∧ p.Charts e P L := by
    rcases h with h|h
    · obtain ⟨L,hL,_,cmp⟩ := h.comparison e P hP
      obtain ⟨r,hr,c⟩ := cmp σ z hz
      obtain ⟨⟨p⟩,hp⟩ := c z r hr subset_rfl
      exact ⟨_,hL,_,hr,p,hp p⟩
    · obtain ⟨r,hr,⟨p⟩⟩ := h.probes σ z hz
      obtain ⟨L,hL,w⟩ := h.laws e
      exact ⟨_,hL,_,hr,p,h.stable σ z r hr p,(w P hP).2 σ z r hr p⟩
  obtain ⟨b⟩ := ch.1
  have mem := Metric.mem_ball_self (x := z) hr
  obtain ⟨s,_,c,f,w⟩ := sunrise st ch a b Metric.isOpen_ball
    ((convex_ball ..).isConnected ⟨_,mem⟩)
  exact ⟨_,mem,s,L,hL,P,c,f,w⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.RefiningArcs
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Geometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.HolomorphicMotion
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.LocalMarkings
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ChartFlow
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring

/-!
# Refinement of sprigs and their analytic branches

Clopen factorization from ReturnBounds lets us lift along an étale target
without refining the base, as soon as we have a lift over the section.
We use this for the finite simultaneous refinement. And when we have
a Desk and need to first pass to a refinement of it (to get the
section lift), we use Calendar.

Also `Wake` and `Ripple` from the Sheet flow, pinning the
analytic germ of the sprig. Here we use IsFlow for holomorphy
on disks, upgrading in the same way as Overlay.

Uses/adapts this project throughout, in particular for étale maps.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

-- Guard against defeq hazards.
set_option maxHeartbeats 25000

namespace PointedArc

open ReturnBounds Polynomial
open scoped TensorProduct

variable {H H' H'' J : Hall} {S : PointedArc H} {T : PointedArc H'} {U : PointedArc H''}
  {p : Pass H' H} {q : Pass H'' H'}

variable {R B : Type} [CommRing R] [CommRing B]

private lemma cancel (f : R →+* B) (hf : f.FormallyEtale)
    {g h : B →+* J.A} (e : g.comp f = h.comp f)
    {D : Type} [CommRing D] [Nontrivial D]
    (x : J.A →+* D) (v : x.comp g = x.comp h) : g = h := by
  let := f.toAlgebra
  let : Algebra.FormallyEtale R B := hf
  let := (h.comp f).toAlgebra
  let g' : B →ₐ[R] J.A := ⟨g, DFunLike.congr_fun e⟩
  let h' : B →ₐ[R] J.A := ⟨h, fun _ => rfl⟩
  suffices g' = h' from congrArg AlgHom.toRingHom this
  let := Algebra.FiniteType.isNoetherianRing J.E J.A
  refine Algebra.FormallyUnramified.ext_of_iInf (RingHom.ker x)
    (Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top x)) fun b => ?_
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun v b

public lemma Amplifies.base_ψ (a : S.Amplifies T p) :
    a.g.ψ.comp S.base.ψ = T.base.ψ.comp p.ψ :=
  congrArg (fun g => g.ψ) a.base

public lemma Amplifies.sect_ψ (a : S.Amplifies T p) :
    T.sect.ψ.comp a.g.ψ = p.ψ.comp S.sect.ψ :=
  congrArg (fun g => g.ψ) a.sect

public lemma Amplifies.poly (a : S.Amplifies T p) :
    a.g.ψ.comp (eval₂RingHom S.base.ψ S.tip) =
    (eval₂RingHom T.base.ψ T.tip).comp (mapRingHom p.ψ) := by
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · simp
    exact DFunLike.congr_fun a.base_ψ x
  · simp [a.tip]

public lemma Amplifies.pointed (a : S.Amplifies T p) (hp : p.Pointed) :
    a.g.Pointed := by
  have h : a.g.lift (T.sect.lift H'.zero) = S.sect.lift (p.lift H'.zero) :=
    congrArg (fun g => g.lift H'.zero) a.sect
  rwa [T.sect_pted, hp, S.sect_pted] at h

public lemma Amplifies.eq (a b : S.Amplifies T p) :
    a = b := by
  suffices a.g = b.g by cases a; cases b; congr
  refine Pass.eq (Hom.ext (cancel _ S.et.formallyEtale (a.poly.trans b.poly.symm) _
    (a.sect_ψ.trans b.sect_ψ.symm))) (T.sect.lift H'.zero) ?_
  exact congrArg (fun g => g.lift H'.zero) (a.sect.trans b.sect.symm)

public lemma Amplifies.etale (a : S.Amplifies T p) (hp : p.ψ.Etale) :
    a.g.ψ.Etale := by
  apply OAI.NumberTheory.Transcendence.MixedTate.BG.et_cancel S.et
  rw [a.poly]
  refine RingHom.Etale.stableUnderComposition _ _ ?_ T.et
  let := p.ψ.toAlgebra
  let := Polynomial.algebra H.A H'.A
  exact RingHom.Etale.isStableUnderBaseChange H.A H'.A H.A[X] H'.A[X] hp

@[expose] public def Amplifies.trans (a : S.Amplifies T p) (b : T.Amplifies U q) :
    S.Amplifies U (p.comp q) where
  g := a.g.comp b.g
  base := by rw [← Pass.comp_assoc, a.base, Pass.comp_assoc, b.base]; rfl
  sect := by rw [Pass.comp_assoc, b.sect, ← Pass.comp_assoc, a.sect]; rfl
  tip := by change b.g.ψ (a.g.ψ _) = _; rw [a.tip, b.tip]

@[expose] public def selfAmplifies (S : PointedArc H) : S.Amplifies S (.id _) where
  g := .id _
  base := rfl
  sect := rfl
  tip := rfl

public lemma extendPass (S : PointedArc H) (g : Pass H J)
    (j : J.A →+* S.J.A) (e : S.sect.ψ.comp j = g.ψ) :
    ∃ f : Pass S.J J, f.ψ = j ∧ f.comp S.sect = g := by
  let u := g.toHom.comp S.base.toHom
  have h : j.comp (algebraMap J.E J.A) = u.ψ.comp (algebraMap J.E J.A) := by
    apply cancel (algebraMap ℚ J.E) (RingHom.formallyEtale_algebraMap.mpr (.of_isSeparable ..))
      (Subsingleton.elim ..) S.sect.ψ
    rw [← RingHom.comp_assoc, e, ← RingHom.comp_assoc]
    congr 1
    change _ = (g.comp (S.base.comp S.sect)).ψ
    rw [S.comp]; rfl
  let v : Hom S.J J :=
    ⟨j, u.le, fun c => (DFunLike.congr_fun h c).trans (u.comm _)⟩
  obtain ⟨f, vf, center⟩ := v.through (S.sect.lift H.zero) (g.lift H.zero) (by
    rw [S.sect.loc_lift, g.loc_lift]
    change (v.comp S.sect.toHom).pt _ = _
    rw [show v.comp S.sect.toHom = g.toHom from Hom.ext e])
  refine ⟨f, vf.symm ▸ rfl, Pass.eq ?_ H.zero center⟩
  rw [Pass.comp_toHom, vf]; exact Hom.ext e

public lemma plant (rocks : Rocks)
    (f : H.A →+* B) (s : B) (q : B →+* H.A)
    (et : (eval₂RingHom f s).Etale)
    (split : q.comp f = .id _) (cut : q s = 0) :
    ∃ (S : PointedArc H) (g : B →+* S.J.A),
      g.comp f = S.base.ψ ∧ g s = S.tip ∧ S.sect.ψ.comp g = q ∧
      ∃ b : B, (letI := g.toAlgebra; IsLocalization.Away b S.J.A) ∧ IsUnit (q b) := by
  let := ((eval₂RingHom f s).comp (algebraMap H.E H.A[X])).toAlgebra
  let := (eval₂RingHom f s).toAlgebra
  let : Algebra.Etale H.A[X] B := et
  have : Algebra.Smooth H.A H.A[X] := {}
  have sm : Algebra.Smooth H.E B := RingHom.Smooth.stableUnderComposition _ _
    (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.comp H.E H.A H.A[X]))
    (inferInstance : Algebra.Smooth H.A[X] B)
  let b : H.A →ₐ[H.E] B := ⟨f, fun c => by
    change f _ = eval₂RingHom f s (algebraMap H.E H.A[X] _)
    rw [IsScalarTower.algebraMap_apply H.E H.A H.A[X], Polynomial.algebraMap_eq]
    simp⟩
  let r : B →ₐ[H.E] H.A := ⟨q, fun c => by
    rw [← b.commutes]
    exact DFunLike.congr_fun split _⟩
  obtain ⟨A, _, _, g, j, _, geom, cl, eg, jq⟩ := rocks.factor r H.geometric
  let J : Hall :=
    { E := H.E
      A := A
      rat := ((algebraMap H.E A).comp (algebraMap ℚ H.E)).toAlgebra
      geometric := geom
      a := ⟨H.a.toRingHom.comp j.toRingHom, fun c =>
        (congrArg H.a (j.commutes c)).trans (H.a.commutes c)⟩ }
  let i : Hom H J := ⟨j.toRingHom, le_rfl, fun c => j.commutes c⟩
  let p : Hom J H :=
    ⟨(g.comp b).toRingHom, le_rfl, fun c => (g.comp b).commutes c⟩
  have h : p.comp i = .id _ := by
    apply Hom.ext
    change ((j.comp g).comp b).toRingHom = _
    rw [jq]
    exact split
  obtain ⟨I, hi, Ipt⟩ := Hom.Anchored.exists_pointed (f := i) rfl
  obtain ⟨P, hp, Ppt⟩ := Hom.Anchored.exists_pointed (f := p)
    (show (p.comp i).pt H.a = H.a from h ▸ rfl)
  have qI : I.ψ.comp g.toRingHom = q := by
    rw [hi]; exact congrArg AlgHom.toRingHom jq
  have nP : g.toRingHom.comp f = P.ψ := by rw [hp]; rfl
  have ip : P.comp I = .id _ :=
    Pass.eq (by rw [Pass.comp_toHom, hp, hi]; exact h) _ (Ppt.comp Ipt)
  have eP : (eval₂RingHom P.ψ (g s)).Etale := by
    rw [← nP]
    rw [show eval₂RingHom (g.toRingHom.comp f) (g s)
        = g.toRingHom.comp (eval₂RingHom f s) by
      apply Polynomial.ringHom_ext <;> simp]
    exact RingHom.Etale.stableUnderComposition _ _ et eg
  let S : PointedArc H :=
    ⟨J, P, I, g s, Ppt, Ipt, ip, (DFunLike.congr_fun qI s).trans cut, eP⟩
  refine ⟨S, g.toRingHom, nP, rfl, qI, ?_⟩
  obtain ⟨e, he, ker⟩ := cl.kernel
  let := g.toRingHom.toAlgebra
  have : IsLocalization.Away (1 - e) A := IsLocalization.away_of_isIdempotentElem
    he.one_sub (by rw [sub_sub_cancel]; exact ker) cl.surj
  refine ⟨1 - e, inferInstanceAs (IsLocalization.Away (1 - e) A), ?_⟩
  rw [← qI]
  exact (IsLocalization.Away.algebraMap_isUnit (1 - e) : IsUnit (algebraMap B A _)).map I.ψ

public lemma exists_sprig (rocks : Rocks) (H : Hall) : Nonempty (PointedArc H) := by
  obtain ⟨S, -⟩ := plant (H := H) rocks C X (evalRingHom 0)
    (by
      rw [show eval₂RingHom C (X : H.A[X]) = RingHom.id _ by
        apply Polynomial.ringHom_ext <;> simp]
      exact (RingHom.etale_algebraMap (R := H.A[X]) (S := H.A[X])).mpr inferInstance)
    (RingHom.ext fun _ => eval_C) eval_X
  exact ⟨S⟩

@[expose] public def amplify (g : Pass T.J S.J)
    (se : g.comp T.sect = S.sect.comp p)
    (ba : g.ψ.comp S.base.ψ = T.base.ψ.comp p.ψ)
    (ti : g.ψ S.tip = T.tip) :
    S.Amplifies T p := by
  refine ⟨g, Pass.eq (Hom.ext ba) (T.sect.lift H'.zero) ?_, se, ti⟩
  change S.base.lift ((g.comp T.sect).lift _) = _
  rw [se]
  change S.base.lift (S.sect.lift (p.lift _)) =
    p.lift (T.base.lift (T.sect.lift _))
  exact (congrArg (fun b => b.lift (p.lift H'.zero)) S.comp).trans
    (congrArg (fun b => p.lift (b.lift H'.zero)) T.comp.symm)

private lemma reroot (rocks : Rocks) (S : PointedArc H)
    (f : S.J.A →+* B) (et : f.Etale) (s : B →+* H.A)
    (e : s.comp f = S.sect.ψ) :
    ∃ (T : PointedArc H) (a : S.Amplifies T (.id _)) (g : B →+* T.J.A),
      g.comp f = a.g.ψ ∧ T.sect.ψ.comp g = s := by
  obtain ⟨T, g, ba, ti, se, -⟩ := plant rocks (f.comp S.base.ψ) (f S.tip) s
    (by
      rw [← show f.comp (eval₂RingHom S.base.ψ S.tip) =
          eval₂RingHom (f.comp S.base.ψ) (f S.tip) from
        RingHom.ext fun _ => hom_eval₂ ..]
      exact RingHom.Etale.stableUnderComposition _ _ S.et et)
    (by
      rw [← RingHom.comp_assoc, e]
      exact congrArg (fun b => b.ψ) S.comp)
    (by change (s.comp f) _ = _; rw [e, S.cut])
  obtain ⟨u, hu, us⟩ := T.extendPass S.sect (g.comp f)
    (by rw [← RingHom.comp_assoc, se, e])
  exact ⟨T, amplify u us (by rw [hu]; exact ba) (by rw [hu]; exact ti),
    g, hu.symm, se⟩

open Algebra.TensorProduct in
public lemma branch (rocks : Rocks) (S : PointedArc H)
    (i : R →+* S.J.A) (f : R →+* J.A) (et : f.Etale)
    (s : Pass H J) (e : S.sect.ψ.comp i = s.ψ.comp f) :
    ∃ (T : PointedArc H) (a : S.Amplifies T (.id _)) (g : Pass T.J J),
      g.ψ.comp f = a.g.ψ.comp i ∧ g.comp T.sect = s := by
  let := i.toAlgebra
  let := f.toAlgebra
  let := (s.ψ.comp f).toAlgebra
  let u : S.J.A →ₐ[R] H.A := ⟨S.sect.ψ, DFunLike.congr_fun e⟩
  let v : J.A →ₐ[R] H.A := ⟨s.ψ, fun _ => rfl⟩
  let L : S.J.A →ₐ[R] S.J.A ⊗[R] J.A := includeLeft
  let r : J.A →ₐ[R] S.J.A ⊗[R] J.A := includeRight
  obtain ⟨T, a, j, co, sect⟩ := reroot rocks S L.toRingHom
    (RingHom.Etale.isStableUnderBaseChange.tensorProduct (R := R) _ et)
    (Algebra.TensorProduct.lift u v (fun _ _ => .all ..)).toRingHom
    (congrArg AlgHom.toRingHom (lift_comp_includeLeft u v (fun _ _ => .all ..)))
  obtain ⟨g, gr, gs⟩ := T.extendPass s (j.comp r.toRingHom) (by
    rw [← RingHom.comp_assoc, sect]
    exact congrArg AlgHom.toRingHom (lift_comp_includeRight u v (fun _ _ => .all ..)))
  refine ⟨T, a, g, ?_, gs⟩
  rw [gr, ← co]
  exact RingHom.ext fun x => congrArg j ((r.commutes x).trans (L.commutes x).symm)

public lemma sect_base_apply (S : PointedArc H) (x : H.A) :
    S.sect.ψ (S.base.ψ x) = x :=
  congrArg (fun g => g.ψ x) S.comp

private lemma join (rocks : Rocks)
    (S : PointedArc H) (T : PointedArc H') (p : Pass H' H)
    (f : Pass J S.J) (et : f.ψ.Etale)
    (s : Pass H' J) (e : f.comp s = S.sect.comp p) :
    ∃ (U : PointedArc H') (_ : T.Amplifies U (.id _)) (a : S.Amplifies U p)
      (b : Pass U.J J), a.g = f.comp b ∧ b.comp U.sect = s := by
  obtain ⟨U, c, b, co, se⟩ := branch rocks T
    ((eval₂RingHom T.base.ψ T.tip).comp (mapRingHom p.ψ))
    (f.ψ.comp (eval₂RingHom S.base.ψ S.tip))
    (RingHom.Etale.stableUnderComposition _ _ S.et et) s (by
      rw [← RingHom.comp_assoc _ _ s.ψ, show s.ψ.comp f.ψ = p.ψ.comp S.sect.ψ from
        congrArg (fun g => g.ψ) e]
      apply Polynomial.ringHom_ext
      · intro x
        simp [sect_base_apply]
      · simp [S.cut, T.cut])
  refine ⟨U, c, amplify (f.comp b) (by rw [Pass.comp_assoc, se, e]) ?_ ?_, b, rfl, se⟩
  · refine RingHom.ext fun x => ?_
    have h := DFunLike.congr_fun co (C x)
    simp at h
    exact h.trans (DFunLike.congr_fun c.base_ψ _)
  · have h := DFunLike.congr_fun co X
    simpa [c.tip] using h

private lemma gatherAll (rocks : Rocks)
    {ι : Type} [Finite ι] {H : ι → Hall} {J : Hall}
    (S : ∀ i, PointedArc (H i)) (p : ∀ i, Pass J (H i)) :
    ∃ T : PointedArc J, ∀ i, Nonempty ((S i).Amplifies T (p i)) := by
  suffices ∀ s : Set ι, ∃ T : PointedArc J, ∀ i ∈ s, Nonempty ((S i).Amplifies T (p i)) from
    (this Set.univ).imp fun _ h i => h i trivial
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    obtain ⟨T⟩ := exists_sprig rocks J
    exact ⟨T, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨T, h⟩ := ih
    obtain ⟨U, b, a, -⟩ := join rocks (S i) T (p i) (.id _)
      (RingHom.etale_algebraMap.mpr inferInstance) _ (Pass.id_comp _)
    refine ⟨U, ?_⟩
    rintro j (rfl | hj)
    · exact ⟨a⟩
    · obtain ⟨c⟩ := h j hj
      exact ⟨c.trans b⟩

variable {K : IntermediateField ℚ ℂ} [IsAlgClosed K]

-- Adapted from MarkedSystems.RouteRefine.in_K (finite étale version with trSol);
-- use act_sol directly.
private lemma in_K {f : R →+* B} (et : f.Etale) {y : B →+* ℂ} {x : R →+* K}
    (h : y.comp f = (algebraMap K ℂ).comp x) (b : B) : y b ∈ K := by
  let := f.toAlgebra
  let : Algebra.Etale R B := et
  let s : Sol (y.comp f) B := ⟨y, fun _ => rfl⟩
  let i : EtEmbedding (OverPoint.ofRing x) (OverPoint.ofRing (y.comp f)) :=
    .ofRing (algebraMap K ℂ) (by
      rw [OverPoint.rv_ofRing, OverPoint.rv_ofRing]
      exact h.symm)
  have iso : i.gen.IsIso := Site.Gen.ofField_isIso _ i.comm
  obtain ⟨t, ht⟩ := (iso.act_bijective (EtSite.sol R B)).surjective
    (s.ofEq (OverPoint.rv_ofRing _).symm)
  have e : y b = ↑(t b : K) :=
    (DFunLike.congr_fun ht b).symm.trans (i.act_sol t b)
  exact e.symm ▸ (t b : K).property

open Filter in
private theorem forestAux [Calendar] (rocks : Rocks) :
    ThermalShift K where
  affine _ := plant rocks
  gather _ S h := gatherAll rocks S (fun i => Desk.arrow (h i))
  through {D} S {J} f y et center := by
    have : Nonempty (Desk K) := ⟨D⟩
    have hm (b) : J.loc y b ∈ K := by
      apply in_K et (y := (J.loc y).toRingHom) (x := D.val.comp S.sect.ψ) _ b
      refine RingHom.ext fun a => ?_
      have : f.pt (J.loc y) = S.sect.pt D.a := by
        rw [← f.loc_lift, center, S.J.loc_zero]
        exact S.sect_pted.anchored.symm
      exact (DFunLike.congr_fun this a).trans (D.eq _).symm
    obtain ⟨D', h, s, sy⟩ := ((eventually_ge_atTop D).and (Desk.eventually_through J y hm)).exists
    obtain ⟨T⟩ := exists_sprig rocks D'.toHall
    obtain ⟨U, _, a, b, g, se⟩ := join rocks S T (Desk.arrow h) f et s (by
      apply Desk.pass_eq
      simp [Pass.comp_lift, sy, center]; rw [S.sect_pted])
    refine ⟨D', h, U, a, b, g, ?_⟩
    rw [← sy, ← se, Pass.comp_lift, ContinuousMap.comp_apply, U.sect_pted]
  pointed_etale a := ⟨a.pointed (Desk.pointed _), a.etale (Desk.etale _)⟩
  unique := fun a b => a.eq b
  trans {_ _ _ _ _ _ h k} a b := by rw [Desk.arrow_trans h k]; exact ⟨a.trans b, rfl⟩

end PointedArc

public theorem ArcRefinementLaws.of_prerequisites [Calendar] (rocks : ReturnBounds.Rocks) : ArcRefinementLaws where
  canopy _ := PointedArc.forestAux rocks

/-! ## Analytic motion -/

namespace PointedArc

open Filter
open scoped _root_.Topology

variable {H : Hall}

private lemma flow (S : PointedArc H) : Sheet.IsFlow (some S.sheet) (Sheet.flow (some S.sheet)) :=
  Sheet.isFlow_of_chart _ (ReturnBounds.local_mark _)

open Polynomial in
private lemma moves (S : PointedArc H) (x : H.Mark) (y : S.J.Mark) (z : ℂ) :
    Sheet.Moves (some S.sheet) (S.J.loc (S.sect.lift x)).toRingHom (S.J.loc y).toRingHom z ↔
      H.loc (S.base.lift y) = H.loc x ∧ S.J.loc y S.tip = z := by
  rw [S.sect.loc_lift, S.base.loc_lift]
  let f := eval₂RingHom S.base.ψ S.tip
  change ((∀ c, S.J.loc y (f (C c)) = H.loc x (S.sect.ψ (f (C c)))) ∧
    S.J.loc y (f X) = H.loc x (S.sect.ψ (f X)) + z) ↔ _
  rw [show S.base.pt (S.J.loc y) = H.loc x ↔ _ from DFunLike.ext_iff]
  simp [f, S.cut, S.sect_base_apply]

private lemma move (S : PointedArc H) :
    ∀ᶠ a in 𝓝 (H.zero, (0 : ℂ)), ContinuousAt (Function.uncurry S.walk) a ∧
      (H.loc (S.base.lift (S.walk a.1 a.2)) = H.loc a.1 ∧
        S.J.loc (S.walk a.1 a.2) S.tip = a.2) ∧
      ∀ (u : ℂ → H.Mark) (v : ℂ → ℂ), (u 0, v 0) = a →
        Glass u 0 → AnalyticAt ℂ v 0 →
        Glass (fun y => S.walk (u y) (v y)) 0 := by
  have c : Continuous (fun a : H.Mark × ℂ => (S.sect.lift a.1, a.2)) :=
    (S.sect.lift.continuous.comp continuous_fst).prodMk continuous_snd
  have t : Tendsto (fun a => (S.sect.lift a.1, a.2)) (𝓝 (H.zero, (0 : ℂ))) (𝓝 (S.J.zero, (0 : ℂ))) := by
    rw [← S.sect_pted]
    exact c.tendsto _
  filter_upwards [t.eventually S.flow.2] with a h
  have ct : ContinuousAt (Function.uncurry S.walk) a := h.1.tendsto.comp (c.tendsto a)
  refine ⟨ct, (S.moves ..).mp h.2.1, ?_⟩
  rintro u v rfl hu hv
  have l := hu.pass S.sect
  exact ⟨ct.tendsto.comp (hu.cont.prodMk_nhds hv.continuousAt),
    h.2.2 _ _ 0 rfl rfl l.cont l.hol hv⟩

private lemma walk_analytic (S : PointedArc H) :
    ∀ᶠ a in 𝓝 (H.zero, (0 : ℂ)),
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        (x : E) (u : E → H.Mark) (v : E → ℂ),
        (u x, v x) = a → Glass u x → AnalyticAt ℂ v x →
        Glass (fun y => S.walk (u y) (v y)) x := by
  filter_upwards [S.move.eventually_nhds] with a h
  rintro E _ _ _ x u v rfl hu hv
  have t := hu.cont.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨h.self_of_nhds.1.tendsto.comp t, fun r => ?_⟩
  apply OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs.analytic
  filter_upwards [t.eventually h, hu.eventually, hv.eventually_analyticAt]
    with y hy huv hvv w
  let l := fun z : ℂ => y + z • w
  have e : l 0 = y := by simp [l]
  have hl : AnalyticAt ℂ l 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact ((hy.2.2 (u ∘ l) (v ∘ l) (by simp only [Function.comp_apply, e])
    (huv.comp_of_eq hl e) (hvv.comp_of_eq hl e)).hol r).differentiableAt

private lemma verify (S : PointedArc H) : S.Steps := by
  have z x : S.walk x 0 = S.sect.lift x := S.flow.1 _
  have z0 : S.walk H.zero 0 = S.J.zero := (z _).trans S.sect_pted
  have t : Tendsto (Function.uncurry S.walk) (𝓝 (H.zero, 0)) (𝓝 S.J.zero) :=
    z0 ▸ S.move.self_of_nhds.1
  refine ⟨z, ?_, ?_⟩
  · have t' : Tendsto (S.base.lift ∘ Function.uncurry S.walk)
        (𝓝 (H.zero, 0)) (𝓝 H.zero) := by
      simpa only [show S.base.lift S.J.zero = _ from S.base_pted] using
        (S.base.lift.continuous.tendsto _).comp t
    obtain ⟨u, o, mem, inj⟩ := H.covering.isLocalHomeomorph.isLocallyInjective H.zero
    have hu := o.mem_nhds mem
    filter_upwards [t' hu, continuous_fst.continuousAt hu, S.move] with a ha ga m
    exact ⟨m.1, inj ha ga m.2.1.1, m.2.1.2⟩
  · obtain ⟨u, hu, un⟩ := Sheet.moves_unique (some S.sheet)
      (fun y => (S.J.loc y).toRingHom) (ReturnBounds.local_mark _) S.J.zero
    have p : Tendsto (fun y => (S.base.lift y, S.J.loc y S.tip))
        (𝓝 S.J.zero) (𝓝 (H.zero, 0)) := by
      have e0 : S.J.loc S.J.zero S.tip = 0 := by
        rw [← S.sect_pted, S.sect.loc_lift, Hom.pt_apply, S.cut, map_zero]
      rw [← S.base_pted, ← e0]
      exact (S.base.lift.continuous.tendsto _).prodMk_nhds
        (((Sol.continuous_apply S.tip).comp S.J.loc.continuous).tendsto _)
    filter_upwards [hu, (t.comp p) hu, p.eventually S.move] with y hy wy m
    exact un _ _ _ wy _ hy ((S.moves ..).mpr m.2.1) ((S.moves ..).mpr ⟨rfl, rfl⟩)

end PointedArc

public theorem Wake.of_prerequisites : Wake where
  steps := PointedArc.verify

public theorem Ripple.of_prerequisites : Ripple where
  glass_walk := PointedArc.walk_analytic

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

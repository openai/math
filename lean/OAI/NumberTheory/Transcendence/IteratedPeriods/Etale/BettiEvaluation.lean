module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointMaps
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Evaluation of Betti cohomology on complex fibers

For a family over a scheme of finite type over an algebraically closed field,
étale comparison after composition to the field produces a Betti class on the
probe of complex points. The resulting class commutes with evaluation and
pullback and detects zero.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiEvaluation

open AlgebraicGeometry CategoryTheory Cell Function Betti SFT

attribute [local implicit_reducible] SFT.baseChangeFunctor SFT.anOver
  SpaceOver.probe SpaceOver.fiber SFT.postFunctor

attribute [local irreducible] Along.pullHet Et.pull CxSh.god CxSh.sectionCx
  Along.pullS

variable {K : Type} [Field K] {X Y : SchFT K} {s : (Sp K).pt ℂ}
  {A : Cell (SFT X.X)} {B : Cell (SFT Y.X)} {D : Cell (SchFT K)}
  (R : Type) [Ring R] (i : ℤ)


abbrev probeToConstant (X : SchFT K) (s : (Sp K).pt ℂ) :
    anProbe (.const (X.pt s) s) ⟶ anFunctor s :=
  Functor.whiskerLeft (anOver _) (SpaceOver.probeOnSet _ (fun _ => rfl))

/-- Betti pull from the base field to the tautological probe. -/
def pullToComplexFiber (f : Along A D X.π) (s : (Sp K).pt ℂ) :
    D.HB s R i →ₗ[R] A.probeB (includeComplexFiber (s := s) X) R i :=
  (f.probePull R i (fun p => p.property)).comp (D.natS R i (probeToConstant X s))

abbrev baseChangeToFieldProbe (X : SchFT K) (s : (Sp K).pt ℂ) :
    baseChangeFunctor X.π ⋙ anProbe (includeComplexFiber (s := s) X) ⟶ anFunctor s :=
  probeBC X.π (fun p => p.property) ≫ probeToConstant X s

lemma pullToComplexFiber_eq_pullS (f : Along A D X.π) (x) :
    pullToComplexFiber R i f s x = f.pullS R i (baseChangeToFieldProbe X s) x := by
  have e := f.natS_pullS R i (baseChangeToFieldProbe X s)
    (probeBC X.π _) (𝟙 _) (probeToConstant X s) (fun _ => rfl) x
  rw [Cell.natS_id] at e
  exact e.symm


def probeToPost (X : SchFT K) (s : (Sp K).pt ℂ) :
    anProbe (includeComplexFiber (s := s) X) ⟶ postFunctor X.π ⋙ anFunctor s where
  app Z := TopCat.ofHom ⟨fun x => ⟨x.val.1,
    (Scheme.pt.pt_comp Z.π X.π _).trans ((congrArg X.π.pt x.property).trans x.val.2.property)⟩,
    continuous_subtype_val.fst.subtype_mk _⟩
  naturality _ _ _ := rfl

instance (Z : SFT X.X) : IsIso ((probeToPost X s).app Z) := by
  let g : C((Z.post X.π).pt s, X.pt s) :=
    ⟨fun z => ⟨Z.π.pt z.val, (Scheme.pt.pt_comp ..).symm.trans z.property⟩,
      (Z.π.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨TopCat.ofHom ⟨fun z => ⟨(z.val, g z), rfl⟩,
    (continuous_subtype_val.prodMk g.continuous).subtype_mk _⟩, ?_, rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  refine Prod.ext rfl (Subtype.ext ?_)
  exact x.property

instance : IsIso (probeToPost X s) := NatIso.isIso_of_isIso_app _

lemma postUnit_comp_baseChangeToFieldProbe (Z : SFT X.X) :
    (anProbe (includeComplexFiber (s := s) X)).map ((postUnit X.π).app Z) ≫
      (baseChangeToFieldProbe X s).app (Z.post X.π) = (probeToPost X s).app Z := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  change ((Z.post X.π).cart X.π).hom.pt (((postUnit X.π).app Z).hom.pt x.val.1) = x.val.1
  rw [← Scheme.pt.pt_comp, postUnit_hom]
  exact Scheme.pt.pt_id _

lemma bijective_pullToComplexFiber_toPost : Bijective (pullToComplexFiber R i (A.toPost X.π) s) := by
  simp_rw [Bijective, Function.Injective, Function.Surjective, pullToComplexFiber_eq_pullS,
    Along.pullS_toPost A R i _ _ postUnit_comp_baseChangeToFieldProbe]
  exact (A.natS_bijective_of_isIso R i (probeToPost X s)).comp
    (A.mapS (postFunctor X.π) (anFunctor s) R i).bijective

lemma evB_pullToComplexFiber (f : Along A D X.π) (x) (z : X.pt s) :
    A.evB R i _ z rfl (pullToComplexFiber R i f s x) =
      f.pullB R i z.property x := by
  unfold pullToComplexFiber
  erw [LinearMap.comp_apply, f.evB_probePull _ _ _ _ _ rfl z.property]
  apply congrArg
  exact (D.evS_onSet _ _ _ _ _ z rfl x).trans
    (DFunLike.congr_fun (D.natS_id R i) x)


variable {q : X ⟶ Y} {d : C(X.pt s, Y.X.pt ℂ)}
  (hq : ∀ z : X.pt s, q.hom.pt (includeComplexFiber X z) = d z)


lemma pullToComplexFiber_comp (f : Along A B q.hom) (g : Along B D Y.π) (x) :
    f.probePull R i hq (B.resB R i d (includeComplexFiber Y) (mapComplexFiber q) hq (pullToComplexFiber R i g s x)) =
      pullToComplexFiber R i (f.comp' g X.π q.over) s x := by
  have h (z) : Y.π.pt (d z) = s := (hq z) ▸ (mapComplexFiber q z).property
  unfold pullToComplexFiber
  erw [LinearMap.comp_apply, LinearMap.comp_apply,
    g.resB_probePull _ _ _ _ _ (d' := .const _ s) (fun _ => rfl) h,
    Along.probePull_comp' R i hq _ _ h]
  apply congrArg; apply congrArg
  unfold Cell.resB
  erw [← Cell.natS_comp_apply]
  rfl

lemma pullToComplexFiber_toPost_eq (g : Along A D X.π) (x) :
    pullToComplexFiber R i (A.toPost X.π) s (Cell.pullB s R i g.vertDesc x) =
      pullToComplexFiber R i g s x := by
  rw [pullToComplexFiber_eq_pullS, pullToComplexFiber_eq_pullS]
  exact (Along.pullS_rcomp R i _ _ _ x).symm.trans
    (by rw [Along.vertDesc_fac])

variable {R i}

public def MatchesEtale (a : A.Het R i) (b : A.probeB (includeComplexFiber (s := s) X) R i) : Prop :=
  ∃ (D : Cell (SchFT K)) (g : Along A D X.π) (x : D.Het R i),
    a = g.pullHet R i x ∧ b = pullToComplexFiber R i g s (D.EB s R i x)

variable {a : A.Het R i} {b : A.probeB (includeComplexFiber (s := s) X) R i}

public theorem MatchesEtale.eval_eq [ArtinKit] (h : MatchesEtale a b) (z : X.pt s) :
    A.evB R i _ z rfl b = A.EB (includeComplexFiber X z) R i a := by
  obtain ⟨_,f,x,rfl,rfl⟩ := h
  rw [evB_pullToComplexFiber]
  exact (Along.EB_pullHet f _ _ z.property x).symm

public theorem MatchesEtale.pull {y z} (h : MatchesEtale (A := B) (s := s) (R := R) (i := i) y z)
    (f : Along A B q.hom) :
    MatchesEtale (f.pullHet R i y)
      (f.probePull R i hq (B.resB R i d (includeComplexFiber Y) (mapComplexFiber q) hq z)) := by
  obtain ⟨D,g,x,rfl,rfl⟩ := h
  exact ⟨D,_,x, by rw [Along.pullHet_comp']; rfl, pullToComplexFiber_comp R i hq f g _⟩

public theorem exists_matchesEtale (s : (Sp K).pt ℂ) (a : A.Het R i) :
    ∃ b, MatchesEtale (s := s) a b := by
  let D := A.post X.π
  let f : Along A D X.π := A.toPost X.π
  let e : D.Het R i ≃ₗ[R] A.Het R i := A.mapEX (postFunctor X.π) (SFT.forget _) R i
  let x : D.Het R i := e.symm a
  have hx : f.pullHet R i x = e x := Along.pullHet_toPost (A := A) (u := X.π) R i x
  exact ⟨pullToComplexFiber R i f s (D.EB s R i x), D, f, x,
    (hx.trans (e.apply_symm_apply a)).symm, rfl⟩

variable [IsAlgClosed K] [ArtinKit] {m : ℕ} [NeZero m]

public theorem exists_etale_of_probe (b : A.probeB (includeComplexFiber (s := s) X) (ZMod m) i) :
    ∃ a, MatchesEtale a b := by
  obtain ⟨c,rfl⟩ := (bijective_pullToComplexFiber_toPost (ZMod m) i).2 b
  obtain ⟨x,rfl⟩ := (ArtinKit.EB _ s m i).2 c
  exact ⟨_,_,A.toPost X.π,x,rfl,rfl⟩

public theorem MatchesEtale.eq_zero {a : A.Het (ZMod m) i} (h : MatchesEtale (s := s) a 0) : a = 0 := by
  obtain ⟨D,g,x,rfl,w⟩ := h
  rw [← pullToComplexFiber_toPost_eq, ← Cell.EB_pullEX] at w
  have t := (ArtinKit.EB _ _ m i).1
    ((bijective_pullToComplexFiber_toPost (ZMod m) i).1 (w.symm.trans (by rw [map_zero, map_zero])))
  rw [← Along.vertDesc_fac g, Along.pullHet_rcomp, LinearMap.comp_apply, t, map_zero]

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiEvaluation

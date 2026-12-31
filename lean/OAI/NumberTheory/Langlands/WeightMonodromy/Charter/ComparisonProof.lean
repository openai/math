module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Comparison
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Foundation
public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI

/-!
# Rephrase Theorem B for the charter
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

open _root_.Filter FRep WeilDegree

set_option autoImplicit false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable [PeriodRings] [LocalWDData] {p : ℕ} [Fact p.Prime]

variable {X Y : GaloisRep p F} {v : FinPlace F}

private lemma cof (h : X.FinitelyRamified) :
    ∀ᶠ v in cofinite, (library p F).Good X v :=
  h.eventually_good.mono fun _ a => ⟨a.1, (unramified ..).mpr a.2⟩

private lemma first (h : (library p F).Good X v)
    (g : LocalWeil v.Comp) (hg : deg g = 1) :
    (library p F).trace X v g = X.aFrobTrace v := by
  have e : AbsGal.degree v.Comp (LocalWeil.toGalois v.Comp g) =
      AbsGal.degree v.Comp (AbsGal.aFrob v.Comp) := by
    apply Multiplicative.toAdd.injective
    rw [LocalWeil.degree_toGalois, ← LocalWeil.deg_eq, hg, Int.cast_one, AbsGal.degree_aFrob]
    rfl
  exact congrArg (LinearMap.trace (QpBar p) (X.loc v))
    (((unramified ..).mp h.2).unramified.eq_of_degree e)

variable {i j : OverQ p}

private lemma sameTrace (hx : X.FinitelyRamified) (hy : Y.FinitelyRamified)
    (h : (library p F).Agree i X j Y) :
    X.SameTrace i Y j := by
  refine eventually_degreeOne_iff.mpr ?_
  filter_upwards [cof hx, cof hy, h] with v x y k e
  obtain ⟨g,t,hg,u,b⟩ := k (e.symm ▸ v.p.property) x y
  exact ⟨t,(first x g hg).symm.trans u,(first y g hg).symm.trans b⟩

private lemma agree (h : X.SameTrace i Y j) :
    (library p F).Agree i X j Y := by
  filter_upwards [eventually_degreeOne_iff.mp h] with v h hv x y
  obtain ⟨t,a,b⟩ := h ((Nat.prime_dvd_prime_iff_eq hv v.p.property).mp
    (hv.dvd_of_dvd_pow v.q_dvd))
  exact ⟨_,t,deg_frob (LocalWeil v.Comp),
    (first x _ (deg_frob _)).trans a,(first y _ (deg_frob _)).trans b⟩

private lemma generated :
    (library p F).Generated X Y ↔ X.withTate.TensorGenerated Y := by
  constructor
  · intro h
    have n : X.withTate.TensorGenerated X ∧ X.withTate.TensorGenerated (tateLine F p 1) :=
      tensorGenerated_prod_iff.mp .self
    induction h with
    | generator => exact n.1
    | tate => exact n.2
    | one => exact .one
    | sum _ _ a b => exact .prod a b
    | tensor _ _ a b => exact .tensor a b
    | dual _ a => exact .dual a
    | subquotient _ e a => exact a.isSubquotient e
  intro h
  induction h with
  | self => exact .sum .generator .tate
  | one => exact .one
  | prod _ _ a b => exact .sum a b
  | tensor _ _ a b => exact .tensor a b
  | dual _ a => exact .dual a
  | sub _ e a => exact .subquotient a e.isSubquotient

universe u
variable {I : Type u} {ι : I → OverQ p} {V : I → GaloisRep p F}

private theorem correspondence
    (good : ∀ {i A}, (library p F).Generated (V i) A →
      A.Geometric ∧ A.Semisimple ∧ A.SameTrace (ι i) A (ι i))
    (full : ∀ i j, (V i).withTate.FullMatch (ι i) (V j).withTate (ι j))
    (gen : ∀ i j, (V i).SameTrace (ι i) (V j) (ι j))
    (tate : ∀ i j, (tateLine F p 1).SameTrace (ι i) (tateLine F p 1) (ι j))
    (lab : ∀ {i j A B}, (library p F).Generated (V i) A →
      (library p F).Generated (V j) B → A.SameTrace (ι i) B (ι j) →
      ∀ τ, A.ht ((ι i).comp τ) = B.ht ((ι j).comp τ)) :
    (library p F).Correspondence ι V := by
  have ok {i A j B} (h : (library p F).Match ι V i A j B) :=
    sameTrace (good h.1).1.finitelyRamified (good h.2.1).1.finitelyRamified h.2.2
  exact {
    geometric := fun h => ⟨(geometric _).mpr (good h).1, (good h).2.1⟩
    total := fun {i _} h j =>
      let ⟨B,t,r⟩ := (full i j).forth (generated.mp h)
      ⟨B,h,generated.mpr t,agree r⟩
    self := fun {i _ _} x y => by
      have t := (good x).2.2
      constructor
      · intro h
        obtain ⟨_,r⟩ := (full i i).equivalence
        have f := generated.mp x
        have e := ((r f f).mpr t).symm.trans ((r f (generated.mp y)).mpr (ok h))
        exact cl_eq_iff.mp (congrArg Subtype.val e)
      · exact fun e => ⟨x,y,agree (t.congr (.refl _) e)⟩
    symm := fun h => ⟨h.2.1,h.1,agree (ok h).symm⟩
    trans := fun h g => ⟨h.1,g.2.1,agree ((ok h).trans (ok g))⟩
    generator := fun i j => ⟨.generator, .generator, agree (gen i j)⟩
    tate := fun i j => ⟨.tate, .tate, agree (tate i j)⟩
    one := fun _ _ => ⟨.one, .one, agree (sameTrace_one ..)⟩
    dual := fun {i _ j _} h => ⟨.dual h.1, .dual h.2.1,
      agree ((full i j).dual ⟨generated.mp h.1, generated.mp h.2.1,ok h⟩).2.2⟩
    operations := fun h g =>
      ⟨⟨.sum h.1 g.1, .sum h.2.1 g.2.1, agree ((ok h).prod (ok g))⟩,
       ⟨.tensor h.1 g.1, .tensor h.2.1 g.2.1, agree ((ok h).tensor (ok g))⟩⟩
    labels := fun h => lab h.1 h.2.1 (ok h)
  }

omit [PeriodRings] [LocalWDData] in
private lemma models {k k' W : Type} [Field k] [Field k'] [CharZero k] [CharZero k']
    [Group W] [TopologicalSpace W] [WeilDegree W] {i : k →+* k'} {d : WD k W} {d' : WD k' W}
    (h : (d.map i).Iso d') :
    Models i (forget d) (forget d') :=
  let ⟨e⟩ := h
  ⟨e.r,e.map_N'⟩

variable {E : IntermediateField ℚ (AlgClosure ℚ)}

private theorem common
    (h : ∀ v : FinPlace F, ∃ d : WD E (LocalWeil v.Comp),
      ∀ i, (d.map ((ι i).comp (algebraMap E (AlgClosure ℚ)))).Iso ((V i).wd v)) :
    (library p F).Common ι V E := by
  intro v
  obtain ⟨d,a⟩ := h v
  exact ⟨⟨_,valid _ d,fun i => models (a i)⟩,
    ⟨_,valid _ (d.map (algebraMap E (AlgClosure ℚ))),
      fun i => models ((d.map_map _ _).trans (a i))⟩⟩

private abbrev member (ok : ∀ i, (V i).TraceOK) (ι : I → OverQ p) (i : I) :
    TraceMember F :=
  ⟨p,V i,ι i,ok i⟩

private theorem extension
    (ok : ∀ i, (V i).TraceOK) {o : I}
    (h : Compatible (member ok ι o) E)
    (a : ∀ i, (member ok ι o).Agrees (member ok ι i))
    (f : ClosureHom F K) :
    let U := fun i => (V i).galRes f
    (library p K).Correspondence ι U ∧ (library p K).CommonForAll ι U E := by
  intro U
  have label {i A} (x : (library p K).Generated (U i) A) :
      (member ok ι i).Label f A :=
    generated.mp x
  have good {i A} (x : (library p K).Generated (U i) A) :
      A.Geometric ∧ A.Semisimple ∧ A.SameTrace (ι i) A (ι i) :=
    h.label (a i) f (label x)
  constructor
  · have m i j := h.match_classes (a i) (a j) f
    exact correspondence good (fun i j => (m i j).with_tate) (fun i j => (m i j).member.2.2)
      (fun i j => ((m i j).tate 1).2.2)
      (fun x y r => (h.labels_ht (a _) (a _) f (label x) (label y) r).1)
  intro A m
  refine common (fun v => ?_)
  have l i := label (m i i).1
  have r i := (good (m i i).1).1.finitelyRamified
  obtain ⟨d,_,e⟩ := h.model_label (a o) f (l o) v
  exact ⟨d,fun i => e (a i) (l i) (sameTrace (r o) (r i) (m o i).2.2)⟩

public theorem compatibility [ExactLocalCompatibility] [LocalWDTheory] :
    ExactCompatibility.{u} (library p) F where
  extensions K _ _ g :=
    let f := ClosureHom.of g
    ⟨⟨f.base,f.bar,f.galMap.toMonoidHom,f.commutes,f.bar_galMap⟩,rfl⟩
  first _ _ k _ _ g h := (first k _ g).trans (first k _ h).symm
  cofinite _ k := cof ((finitelyRamified _).mp k)
  good X v hx hv :=
    have g := (geometric _).mp hx
    have k : X.Good v := ⟨hv.1,(unramified ..).mp hv.2⟩
    ⟨(g.wd_unramified k).1,g.wd_iso_of_good k⟩
  main ι V o hv hg ha := by
    have r i := (finitelyRamified _).mp (hv i).2.1
    have ok i : (V i).TraceOK := ⟨(hv i).1,r i,(hv i).2.2⟩
    obtain ⟨E,n,h⟩ := ExactLocalCompatibility.main (member ok ι o) ((geometric _).mp hg)
    have a i : (member ok ι o).Agrees (member ok ι i) := by
      by_cases e : i = o
      · rw [e]; exact h.self
      · exact sameTrace (r o) (r i) (ha i e)
    refine ⟨fun i => (geometric _).mpr (h.geometric (a i)), E,n,common ?_,?_⟩
    · intro v
      obtain ⟨d,l⟩ := h.model v
      exact ⟨d,fun i => @l (member ok ι i) (a i)⟩
    intro K _ _ e
    let f : ClosureHom F K := ⟨e.emb,e.bar,e.extends_emb⟩
    have t : e.gal = f.galMap.toMonoidHom :=
      MonoidHom.ext fun g => AlgEquiv.ext fun x => e.bar.injective
        ((e.compatible g x).trans (f.bar_galMap g x).symm)
    rw [t]
    exact extension ok h a f

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter

module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsTest
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API

/-! # Atlas equations and the input representation

Proof of the bridge. From the usual chart/overlap equations we get our
input data; conversely we can produce graph equations on any atlas.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.AtlasProof

open AGFrame Symbolic

open PP

/-! ## Polynomial equations for relations on affines -/

section
variable {R A : Type} [CommRing R] [CommRing A]

open Limits in
lemma tests_eq [IsNoetherianRing R] {Z : Scheme.{0}} [Z.IsSeparated] (x y : Z.pt R) :
    ∃ L : List R, ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (σ : R →+* A),
      (∀ r ∈ L, σ r = 0) ↔ x.map σ = y.map σ := by
  let i := equalizer.ι x.hom y.hom
  obtain ⟨L,h⟩ := (ImmTest.iff_list false i).mp (inferInstance : IsClosedImmersion i)
  refine ⟨L,?_⟩
  intro A _ _ σ
  specialize h (Sp.pt σ)
  rw [Sp.toRingHom_pt] at h
  refine h.symm.trans ?_
  rw [← Scheme.pt.pt_hom, ← Scheme.pt.pt_hom]
  constructor
  · rintro ⟨t,ht⟩
    rw [← ht, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp]
    rw [show i ≫ x.hom = i ≫ y.hom from equalizer.condition ..]
  · intro e
    exact ⟨⟨equalizer.lift (Sp.pt σ).hom (congrArg Scheme.pt.hom e)⟩,
      Scheme.pt.ext (equalizer.lift_ι ..)⟩

open MvPolynomial

variable (P Q : AP R)

abbrev SumVars := Fin P.n ⊕ Fin Q.n

def both : Eqns R (SumVars P Q) :=
  ⟨P.eqns.rels.map (rename Sum.inl) ++ Q.eqns.rels.map (rename Sum.inr)⟩

lemma solves_both (ρ : R →+* A) (a) :
    (both P Q).Solves ρ a ↔
      P.eqns.Solves ρ (a ∘ Sum.inl) ∧ Q.eqns.Solves ρ (a ∘ Sum.inr) := by
  simp only [both,Eqns.Solves,List.forall_mem_append,List.forall_mem_map,eval₂_rename]

variable {Z : SchFT R}

def coincides (f : P.obj ⟶ Z) (g : Q.obj ⟶ Z) :
    Pred R (SumVars P Q) :=
  fun _ _ _ ρ a =>
    ∃ (x : P.obj.pt (Sp.pt ρ)) (y : Q.obj.pt (Sp.pt ρ)),
      f.pt x = g.pt y ∧ a ∘ Sum.inl = P.atPt x.1 ∧ a ∘ Sum.inr = Q.atPt y.1

lemma baseChange_coord {ι : Type} {E : Eqns R ι} {x : P.obj.X.pt E.Ring}
    (hb : P.obj.π.pt x = Sp.pt E.base)
    {k : Fin P.n → ι} (hx : P.atPt x = E.gen ∘ k)
    {ρ : R →+* A} {a} (h : E.Solves ρ a) :
    P.obj.π.pt (x.map (E.lift ρ a h)) = Sp.pt ρ ∧
      P.atPt (x.map (E.lift ρ a h)) = a ∘ k := by
  simp [hb,hx,funext_iff]

lemma equations_coincides [IsNoetherianRing R] (f : P.obj ⟶ Z) (g : Q.obj ⟶ Z) :
    ∃ l, Codes (equations l) (coincides P Q f g) := by
  let E := both P Q
  have h := (solves_both ..).mp E.solves
  obtain ⟨x,x₀,x₁⟩ := (P.exists_pt_iff ..).mpr h.1
  obtain ⟨y,y₀,y₁⟩ := (Q.exists_pt_iff ..).mpr h.2
  have : Z.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Z.π]
    infer_instance
  obtain ⟨l,H⟩ := tests_eq (f.hom.pt x) (g.hom.pt y)
  choose poly eq using E.quot_surjective
  use E.rels ++ l.map poly
  intro A _ _ ρ a
  rw [holds_equations,List.forall_mem_append,List.forall_mem_map]
  change E.Solves ρ a ∧ _ ↔ _

  have hs : coincides P Q f g ρ a → E.Solves ρ a := by
    rintro ⟨p,q,_,hp,hq⟩
    exact (solves_both ..).mpr
      ⟨(P.exists_pt_iff ..).mp ⟨p.1,p.2,hp.symm⟩,
       (Q.exists_pt_iff ..).mp ⟨q.1,q.2,hq.symm⟩⟩
  refine Iff.trans (and_congr_right fun k => ?_) ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩

  simp only [← E.lift_quot ρ a k,eq,H,← Scheme.pt.pt_map]
  obtain ⟨pb,pa⟩ := baseChange_coord P x₀ x₁ k
  obtain ⟨qb,qa⟩ := baseChange_coord Q y₀ y₁ k
  refine ⟨fun e => ⟨⟨_,pb⟩,⟨_,qb⟩,Subtype.ext e,pa.symm,qa.symm⟩, ?_⟩
  rintro ⟨p,q,e,ha,hb⟩
  rw [P.pt_ext (pb.trans p.2.symm) (pa.trans ha),
      Q.pt_ext (qb.trans q.2.symm) (qa.trans hb)]
  exact congrArg Subtype.val e

end

lemma charts_eq {R : Type} [CommRing R] {X Y : SchFT R}
    (a : AGAtlas X) (b : AGAtlas Y) (f : X ⟶ Y) (i j) :
    a.onCharts b f i j = coincides _ _ ((a.chart i).f ≫ f) (b.chart j).f := by
  apply pred_ext
  intro _ _ _ ρ t
  simp only [AGAtlas.onCharts,coincides,Subtype.ext_iff,pt_val,comp_hom,Scheme.pt.pt_comp]
  constructor
  · rintro ⟨x,y,h,e,k⟩
    exact ⟨⟨x,h⟩,⟨y, by rw [← (b.chart j).f.pt_over,← e]; simpa⟩,e,k⟩
  · exact fun ⟨x,y,k⟩ => ⟨x.val,y.val,x.2,k⟩

@[local effect] lemma eppCoincides :
    Can (ER R, ESCH R Z, INPUT (P Q : AP R) (f : P.obj ⟶ Z) (g : Q.obj ⟶ Z),
      epp (coincides P Q f g)) := by
  eff_intro' R Z P Q f g
  eff_symbolic
  unfold coincides
  eff

@[local effect] lemma toGraph [SchAPI] : GoalOf @AtlasBridge.toGraphEquations := by
  eff_intro' R X Y a b f i j
  rw [charts_eq]
  eff_search
  · exact equations_coincides ..
  · eff
  · eff

lemma toEq [SchAPI] : GoalOf @AtlasBridge.toEquations := by
  eff

/-! ## From atlas equations -/

local macro "ATLAS " R:ident X:ident a:ident ", " t:term : term =>
  `(ALL ($X:ident : SchFT $R) ($a:ident : AGAtlas $X),
    letI := AGAtlas.frame $a
    AGAtlas.equations $a ⟶ₑ $t)

@[local effect] lemma width :
    Can (RR R, ATLAS R X a, getE a.width) := by
  unfold AGAtlas.width; eff

@[local effect high] lemma arityFrame :
    Can (RR R, ATLAS R X a, getE (arity X)) := by
  eff_intro' R X a
  eff_change getE (a.n + a.width)
  eff

@[local effect] lemma index :
    Can (RR R, ATLAS R X a, INPUT i, getE (a.index i)) := by
  unfold AGAtlas.index AGAtlas.slot; eff

@[local effect] lemma tag :
    Can (SL D A δ G, RR R, ATLAS R X a,
      INPUT i, ALL t, kTuple G t ⟶ₑ kP G (a.tag t i)) := by
  unfold AGAtlas.tag; eff

@[local effect] lemma eppCharts :
    Can (ER R, ATLAS R X a, ATLAS R Y b, ALL f,
      a.graphEquations b f ⟶ₑ INPUT i j, epp (a.onCharts b f i j)) := by
  eff_intro' R X a Y b f +alg i j
  eff_obtain l h := alg i j
  · eff
  · eff
  eff_use equations l
  · eff
  · exact h

@[local effect] lemma chartsP :
    Can (ER R, LOCALMODEL R A ρ G, ATLAS R X a, ATLAS R Y b, ALL f,
      a.graphEquations b f ⟶ₑ INPUT i j, ALL t, kTuple G t ⟶ₑ
        kP G (a.onCharts b f i j ρ t)) := by
  eff_intro' R A ρ G X a Y b f i j t
  eff_change kP G (applied (a.onCharts b f i j) ρ t)
  eff

lemma fromGraph : GoalOf @AtlasBridge.fromGraphEquations := by
  eff_intro' R X Y a b f
  eff_symbolic
  simp only [AGAtlas.graph_iff]
  eff (full)

@[local effect] lemma fromScheme :
    Can (ERING R, ATLAS R X a, schemeData X) := by
  eff_intro' R X a
  let := a.frame
  eff_change getE (arity X) ∧ₑ getE (𝟙 X)
  eff_split
  · eff
  · eff_apply fromGraph <;> eff

lemma chartAction {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {X : SchFT R} (a : AGAtlas X) (i) {s : (Sp R).pt A}
    (x : (a.chart i).P.obj.pt s) (y : X.pt s) :
    letI := a.frame
    (a.chart i).f.pt x = y ↔
      ∃ t, a.tag t i ∧ names (t ∘ a.index i) x.1 ∧ names t y.1 := by
  let := a.frame
  constructor
  · rintro rfl
    obtain ⟨b,h⟩ := exists_name x.1
    obtain ⟨t,g,rfl⟩ := a.exists_name_tuple i b
    exact ⟨t,g,h,i,g,x.1,rfl,h⟩
  · rintro ⟨t,g,h,k⟩
    exact (uniqueNamed k (y := (a.chart i).f.pt x) ⟨i,g,x.1,rfl,h⟩).symm

@[local effect] lemma fromChart :
    Can (ERING R, ATLAS R X a, INPUT i, getE (a.chart i).f) := by
  eff_intro' R X a i
  let := a.frame
  eff_aux eff_apply introHomGraph
  simp only [chartAction]
  eff (full)

lemma fromEq : GoalOf @AtlasBridge.fromEquations := by
  eff_intro' R X a
  let := a.frame
  eff_split
  · eff
  eff_rep
  eff_split
  · eff
  eff_intro i
  eff_rep; eff

theorem assemblyStep [SchAPI] : AtlasBridge where
  toGraphEquations := toGraph
  toEquations := toEq
  fromGraphEquations := fromGraph
  fromEquations := fromEq

end OAI.NumberTheory.Transcendence.Effective.AtlasProof

module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocExact
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Stalk cohomology from local lifting and effacement

A pointed comparison of sites computes the cohomology of a stalk when
classes lift locally and classes vanishing at the point become zero
after refinement. For derived sections it suffices to check the
cohomology sheaves through the degree in question.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Opposite Function

/-- A comparison functor with maps from one object to all probes through
the chosen point. -/
structure SiteComparison (S G : Site) where
  chart : S.Obj ⥤ G.Obj
  p : S.pt
  fiber : G.Obj
  pointMap {U} : S.ptOver U p → (fiber ⟶ chart.obj U)
  pointMap_naturality {U V} (x : S.ptOver U p) (f : U ⟶ V) :
    pointMap x ≫ chart.map f = pointMap (S.map f p x)

namespace SiteComparison

variable {S G : Site} (F : SiteComparison S G)
  {P : G.Objᵒᵖ ⥤ Cx} {Q : G.Objᵒᵖ ⥤ Cx}
  {i j : ℤ}

/-- Local lifting and effacement in degree `i`. -/
structure ComputesStalkCohomology (P : G.Objᵒᵖ ⥤ Cx) (i : ℤ) : Prop where
  kill {U} (x : S.ptOver U F.p) (a) (h : (P.map (F.pointMap x).op).H i a = 0) :
    ∃ (V : S.Obj) (y : S.ptOver V F.p) (g : V ⟶ U), S.map g F.p y = x ∧
      (P.map (F.chart.map g).op).H i a = 0
  lift (b : (P.obj (op F.fiber)).H i) :
    ∃ (U : S.Obj) (x : S.ptOver U F.p), ∃ a, (P.map (F.pointMap x).op).H i a = b


lemma computesStalk_iff_of_natural_isos (t : ∀ U, (P.obj (op U)).H i →+ (Q.obj (op U)).H j)
    (bij : ∀ U, Bijective (t U))
    (comm : ∀ {V U} (f : V ⟶ U) x, t V ((P.map f.op).H i x) =
      (Q.map f.op).H j (t U x)) :
    F.ComputesStalkCohomology P i ↔ F.ComputesStalkCohomology Q j := by
  have k {U V} (f : V ⟶ U) x :
      (Q.map f.op).H j (t U x) = 0 ↔ (P.map f.op).H i x = 0 := by
    rw [← comm, ← map_zero (t V), (bij V).1.eq_iff]
  constructor
  · intro h
    constructor
    · intro U x a e
      obtain ⟨b,rfl⟩ := (bij _).2 a
      obtain ⟨V,y,g,w,j⟩ := h.kill x b ((k _ b).mp e)
      exact ⟨V,y,g,w,(k _ b).mpr j⟩
    · intro b
      obtain ⟨z,rfl⟩ := (bij _).2 b
      obtain ⟨U,x,a,rfl⟩ := h.lift z
      exact ⟨U,x,t _ a,(comm _ a).symm⟩
  · intro h
    constructor
    · intro U x a e
      obtain ⟨V,y,g,w,j⟩ := h.kill x _ ((k _ a).mpr e)
      exact ⟨V,y,g,w,(k _ a).mp j⟩
    · intro b
      obtain ⟨U,x,a,e⟩ := h.lift (t _ b)
      obtain ⟨c,rfl⟩ := (bij _).2 a
      exact ⟨U,x,c,(bij _).1 ((comm _ c).trans e)⟩


abbrev pullbackPresheaf (P : G.Objᵒᵖ ⥤ Cx) := F.chart.op ⋙ P


def stalkToFiber (P : G.Objᵒᵖ ⥤ Cx) :
    (S.assocCx (F.pullbackPresheaf P)).stalk F.p ⟶ₖ P.obj (op F.fiber) :=
  S.germCxLift _ (fun _ x => P.map (F.pointMap x).op) (by
    intro U V g y i s
    rw [← F.pointMap_naturality, op_comp, P.map_comp]
    rfl)

lemma stalkToFiber_germ {U} (x : S.ptOver U F.p) (a) :
    (F.stalkToFiber P).H i ((S.cxGerm (F.pullbackPresheaf P) x).H i a) =
      (P.map (F.pointMap x).op).H i a := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rfl

lemma computesStalk_iff_bijective : F.ComputesStalkCohomology P i ↔ Bijective ((F.stalkToFiber P).H i) := by
  constructor
  · intro w
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a e
      obtain ⟨U,x,b,rfl⟩ := S.cxGerm_H_surj _ _ a
      rw [F.stalkToFiber_germ] at e
      exact (S.cxGerm_H_eq_zero _ _ _ _).mpr (w.kill x b e)
    · intro b
      obtain ⟨U,x,a,rfl⟩ := w.lift b
      exact ⟨_, F.stalkToFiber_germ x a⟩
  · intro h
    constructor
    · intro U x a e
      refine (S.cxGerm_H_eq_zero (F.pullbackPresheaf P) _ _ _).mp (h.1 ?_)
      rw [map_zero, F.stalkToFiber_germ, e]
    · intro b
      obtain ⟨c,rfl⟩ := h.2 b
      obtain ⟨U,x,a,rfl⟩ := S.cxGerm_H_surj _ _ c
      exact ⟨U,x,a,(F.stalkToFiber_germ x a).symm⟩

open CxSh

abbrev derivedSections (X : CxSh G) := X.god.presheaf
abbrev ComputesDerivedStalk (X : CxSh G) := ∀ i, F.ComputesStalkCohomology (derivedSections X) i

variable {X : CxSh G} {Y : CxSh G} {Z : CxSh G}

lemma computesStalk_iff_of_cochains (a : X.Hom Y)
    (h : ∀ U, Bijective ((a.onCochains (G.yon U)).H i)) :
    F.ComputesStalkCohomology (derivedSections X) i ↔ F.ComputesStalkCohomology (derivedSections Y) i :=
  F.computesStalk_iff_of_natural_isos _ h (fun f x => by
    simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
    exact congrArg (fun b => Cx.Hom.H b i x) (a.onCochains_res (G.yonMap f)))

lemma computesDerivedStalk_iff_of_qiso {a : X.Hom Y} (h : a.Qiso) :
    F.ComputesDerivedStalk X ↔ F.ComputesDerivedStalk Y :=
  forall_congr' fun _ => F.computesStalk_iff_of_cochains a (fun _ => h.onCochains _ _)

lemma computesDerivedStalk_iff_qiso : F.ComputesDerivedStalk X ↔ (F.stalkToFiber (derivedSections X)).Qiso :=
  forall_congr' fun _ => F.computesStalk_iff_bijective

def derivedSectionsNat (a : X.Hom Y) :
    Cx.NatX (F.pullbackPresheaf (derivedSections X)) (F.pullbackPresheaf (derivedSections Y)) where
  app U := a.onCochains (G.yon (F.chart.obj U.unop))
  naturality g := (a.onCochains_res (G.yonMap (F.chart.map g.unop))).symm


lemma stalkToFiber_natural (a : X.Hom Y) :
    (a.onCochains (G.yon F.fiber)).comp (F.stalkToFiber (derivedSections X)) =
      (F.stalkToFiber (derivedSections Y)).comp ((S.assocMap _ (F.derivedSectionsNat a)).app F.p) := by
  refine Cx.Hom.ext fun i x => ?_
  obtain ⟨U,y,b,rfl⟩ := S.cxGerm_surj _ _ x
  exact Cx.Hom.congr_f (a.onCochains_res (G.yonMap (F.pointMap y))) b

lemma computesDerivedStalk_of_shortExact {a : X.Hom Y} {b : Y.Hom Z} (s : ShortExact a b)
    (hx : F.ComputesDerivedStalk X) (hz : F.ComputesDerivedStalk Z) : F.ComputesDerivedStalk Y := by
  rw [computesDerivedStalk_iff_qiso] at *
  exact ((S.assocMap_shortExact (f := F.derivedSectionsNat a) (g := F.derivedSectionsNat b)
    (fun _ => s.onCochains _) F.p).maps (s.onCochains _) _ _ _
    (F.stalkToFiber_natural a) (F.stalkToFiber_natural b)).mid hx hz

lemma computesDerivedStalk_of_acyclic (z : ∀ p, (X.stalk p).Acyclic) : F.ComputesDerivedStalk X := by
  have q : (0 : X.Hom X).Qiso := fun p i =>
    ⟨fun _ _ _ => (z p i).elim _ _, fun _ => ⟨0, (z p i).elim _ _⟩⟩
  intro i
  have h (U : G.Obj) : Subsingleton (((derivedSections X).obj (op U)).H i) := by
    have e := (q.onCochains (G.yon U) i).1
    rw [Hom.onCochains_zero] at e
    exact ⟨fun _ _ => e (by simp)⟩
  constructor
  · exact fun x a _ => ⟨_, x, 𝟙 _, S.map_id .., (h _).elim ..⟩
  · intro b
    obtain ⟨U,⟨x⟩⟩ := S.inhabited F.p
    exact ⟨U, x, 0, (h _).elim ..⟩

/-- Compute stalk cohomology by induction on the Postnikov truncations. -/
theorem computesStalk_of_postnikov {r : ℤ} (hr : X.IsHGE r)
    (h : ∀ k, r ≤ k → k ≤ i → F.ComputesDerivedStalk ((X.H k).single k)) :
    F.ComputesStalkCohomology (derivedSections X) i := by
  apply (F.computesStalk_iff_of_cochains (X.truncLE i).ι
    (fun U => truncLE.qisoLE.onCochains _ i le_rfl)).mp
  suffices ∀ k, k ≤ i → F.ComputesDerivedStalk (X.truncLE k).cx from this i le_rfl i
  intro k
  induction k using Int.inductionOn' (b := r - 1) with
  | zero =>
    exact fun _ => F.computesDerivedStalk_of_acyclic (truncLE.acyclic_of_lt hr (by omega))
  | pred k _ _ =>
    exact fun _ => F.computesDerivedStalk_of_acyclic (truncLE.acyclic_of_lt hr (by omega))
  | succ k _ ih =>
    intro hk
    exact F.computesDerivedStalk_of_shortExact (truncLE.shortExact _ _)
      ((F.computesDerivedStalk_iff_of_qiso (truncGEKer.qiso_inclusion rfl)).mp (ih (by omega)))
      (h _ (by omega) hk)

lemma computesDerivedStalk_shift {M : AbSh G} (h : F.ComputesDerivedStalk (M.single 0)) (k : ℤ) :
    F.ComputesDerivedStalk (M.single k) :=
  fun i => (F.computesStalk_iff_of_natural_isos (fun U =>
    (M.shiftEquivOn (G.yon U) (sub_add_cancel i k)).toAddMonoidHom)
    (fun U => (M.shiftEquivOn (G.yon U) (sub_add_cancel i k)).bijective)
    (fun f => M.shiftEquivOn_res (G.yonMap f) _)).mpr (h (i-k))

end SiteComparison
end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

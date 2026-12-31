module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ViewGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

/-!
# Positioning of marking approvals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


open Forms Opposite

/-! Extension of local matching to sheaves. -/

namespace Match

variable {D : Display k} {F G : D.Psh}
  (r : ∀ X, SAt F X → SAt G X → Prop)

def Here (X) (s : SAt F X) (t : SAt G X) : Prop :=
  Locally X fun Y f => r Y (rsec F f s) (rsec G f t)

theorem through (hg : Presheaf.IsSheaf D.J G)
    (map : ∀ {X Y s t}, r X s t → ∀ f : Y ⟶ X, r Y (rsec F f s) (rsec G f t))
    (hit : ∀ X s, Locally X fun Y f => ∃ t, r Y (rsec F f s) t)
    (fn : ∀ {X s t t'}, r X s t → r X s t' → t = t')
    (X s) : ∃! t, Here r X s t := by
  obtain ⟨t,h,-⟩ := existsUnique_glue hg _ (hit X s)
    (fun _ _ _ h _ f => by rw [rsec_comp]; exact map h f)
    (fun _ _ _ _ => fn)
  have ht : Here r X s t := (hit X s).mono (by
    rintro _ f ⟨u,hf⟩
    rw [h f u hf]; exact hf)
  exact ⟨t,ht,fun _ h' => Locally.eq hg ((Locally.and h' ht).mono (fun _ _ g => fn g.1 g.2))⟩

end Match


/-! The component sheaves match along terminal tests. -/

def finish : View e (terminal k) (terminal l) where
  data _ := ⟨⟩
  map' f := terminalArrow (e.map (baseMap f))
  id' _ := rfl
  comp' _ _ := rfl
  base' _ := rfl

abbrev first (k : Type) [Field k] := Component.presheaf (terminal k)
abbrev nextF := e.finish.functor.op ⋙ first l

def other (x : Clock R) : Component (e.al R) :=
  Clock.component x

theorem component_iff [HaveComponent k] [HaveComponent l] (x y : Clock R) :
    x.component = y.component ↔ e.other x = e.other y := by
  rw [other,other,Clock.component_eq,Clock.component_eq]
  have hr : e.finish.Reindex := by
    constructor
    · constructor
      · rintro ⟨S,_⟩ ⟨T,_⟩ h
        cases e.obj_bijective.injective (congrArg Display.Test.base h)
        rfl
      · rintro ⟨S,_⟩
        obtain ⟨S,rfl⟩ := e.obj_bijective.surjective S
        exact ⟨terminalTest S,rfl⟩
    · intro X Y; constructor
      · exact fun _ _ h => terminal_ext (congrArg e.pull (congrArg baseMap h))
      · exact fun f => ⟨terminalArrow (e.pull (baseMap f)), rfl⟩
  exact hr.locally (terminalTest (op R)) (fun _ f =>
    (x.map (CommAlgCat.Hom.hom (baseMap f).unop).toRingHom).Path
      (y.map (CommAlgCat.Hom.hom (baseMap f).unop).toRingHom))

namespace ClockSync

def relate (X) (s : SAt (first k) X) (t : SAt (e.nextF) X) : Prop :=
  ∃ x : Clock X.base.unop, x.component = s ∧ e.other x = t

theorem relate_map {X Y s t} (h : relate e X s t) (f : Y ⟶ X) :
    relate e Y (rsec (first k) f s) (rsec e.nextF f t) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨_, (x.map_component (baseMap f).unop).symm,
    (Clock.map_component _ (baseMap (e.finish.map f)).unop).symm⟩

variable [HaveComponent k] [HaveComponent l]

theorem forward (X s) : ∃! t, Match.Here (relate e) X s t := by
  refine Match.through _ (e.finish.isSheaf (Component.isSheaf _)) (relate_map e) ?_ ?_ _ _
  · intro X s
    refine (Component.locally s).mono ?_
    rintro _ _ ⟨x,hx⟩
    exact ⟨_,x,hx,rfl⟩
  · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,h,rfl⟩
    exact (e.component_iff x y).mp h.symm

theorem backward (X t) : ∃! s, Match.Here (relate e) X s t := by
  refine Match.through (fun Y t s => relate e Y s t) (Component.isSheaf _)
    (fun h => relate_map e h) ?_ ?_ _ _
  · intro X t
    refine (e.finish.comapLocally (Component.locally t)).mono ?_
    rintro _ _ ⟨x,hx⟩
    exact ⟨_,x,rfl,hx⟩
  · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,h⟩
    exact (e.component_iff x y).mpr h.symm

def equiv (X) : SAt (first k) X ≃ SAt (e.nextF) X where
  toFun s := (forward e X s).exists.choose
  invFun t := (backward e X t).exists.choose
  left_inv _ := (backward ..).unique (backward ..).exists.choose_spec
    (forward ..).exists.choose_spec
  right_inv _ := (forward ..).unique (forward ..).exists.choose_spec
    (backward ..).exists.choose_spec

theorem spec (X s) : Match.Here (relate e) X s (equiv e X s) :=
  (forward ..).exists.choose_spec

end ClockSync

variable [HaveComponent k] [HaveComponent l]

def component (R) : Component R ≃ Component (e.al R) :=
  ClockSync.equiv e (terminalTest (op R))

theorem component_clock (x : Clock R) :
    e.component R x.component = e.other x :=
  (ClockSync.forward e (terminalTest (op R)) x.component).unique (ClockSync.spec ..)
    (Locally.all fun _ f => ClockSync.relate_map e ⟨x,rfl,rfl⟩ f)

theorem component_map (f : R ⟶ S) (c) :
    e.component S (Component.map f c) = Component.map (e.via f) (e.component R c) := by
  let g := terminalArrow f.op
  exact (ClockSync.forward e _ (rsec (first k) g c)).unique (ClockSync.spec ..)
    (((Locally.pull (ClockSync.spec e (terminalTest (op R)) c)) g).mono (fun _ _ h => by
      erw [rsec_comp,rsec_comp] at h; exact h))


theorem component_locus (c : Component R) (n) :
    c.locus n = (e.component R c).locus n := by
  let c' := e.component R c
  let X := terminalTest (op R)
  have h : Locally X (fun _ f =>
      preimage (baseMap f) (c.locus n) = preimage (baseMap f) (c'.locus n)) := by
    refine Locally.mono (ClockSync.spec e X c) ?_
    rintro Y f ⟨x,eq,eq'⟩
    change x.component = c.map (baseMap f).unop at eq
    change Clock.component (R := e.al Y.base.unop) x = c'.map (e.via (baseMap f).unop) at eq'
    have g := Component.locus_map (baseMap f).unop c n
    have g' := Component.locus_map (e.via (baseMap f).unop) c' n
    rw [← eq,Clock.locus_component] at g
    rw [← eq',Clock.locus_component] at g'
    exact g.symm.trans g'
  exact le_antisymm
    (Locally.open_le (X := X) (h.mono (fun _ _ x => x.le)))
    (Locally.open_le (X := X) (h.mono (fun _ _ x => x.ge)))

variable {D : Display l} (m : Markings D)

def markings : Markings (e.site D) :=
  fun n => (m n).view (e.visit D)


theorem marking_approved (X c) :
    c ∈ (e.markings m).approvals.approved X ↔
    e.component _ c ∈ m.approvals.approved ((e.visit D).obj X) := by
  constructor
  · rintro ⟨r,rfl⟩
    obtain ⟨g,hg⟩ : ∃ g : ∀ Y : D.Test, Component Y.base.unop,
        ∀ Z, g ((e.visit D).obj Z) = e.component _ (r.val Z) := by
      let π := Equiv.piCongrLeft' (fun Y : D.Test => Component Y.base.unop)
        (Equiv.ofBijective _ (e.visit_reindex D).obj).symm
      obtain ⟨g,h⟩ := π.surjective (fun Z => e.component _ (r.val Z))
      exact ⟨g,congrFun h⟩
    refine ⟨⟨g, ?_, ?_⟩, hg X⟩
    · intro Y Z
      obtain ⟨Y,rfl⟩ := (e.visit_reindex D).obj.surjective Y
      obtain ⟨Z,rfl⟩ := (e.visit_reindex D).obj.surjective Z
      intro f
      rw [hg,hg]
      exact (e.component_map (baseMap (X := Y) (Y := Z) f).unop _).symm.trans
        (congrArg _ (r.natural f))
    · intro Z n
      obtain ⟨Z,rfl⟩ := (e.visit_reindex D).obj.surjective Z
      erw [hg, ← e.component_locus]
      exact r.compatible _ n

  · rintro ⟨r,hr⟩
    refine ⟨⟨fun Z => (e.component _).symm (r.val ((e.visit D).obj Z)), ?_, ?_⟩,
      (e.component _).symm_apply_eq.mpr hr⟩
    · intro Y Z f
      apply (e.component _).injective
      erw [component_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact r.natural ((e.visit D).map f)
    · intro Z n
      rw [e.component_locus, Equiv.apply_symm_apply]
      exact r.compatible _ n

theorem marking_trust {X S} (f : ((X : (e.site D).Test).base.unop) ⟶ S) (mask) :
    TrustedBy ((e.markings m).approvals.approved X) f mask ↔
    TrustedBy (m.approvals.approved ((e.visit D).obj X)) (e.via f) mask := by
  constructor
  · rintro ⟨c,hc,x,rfl,h⟩
    exact ⟨_,(e.marking_approved m ..).mp hc,x,rfl,
      (e.component_clock x).symm.trans ((congrArg _ h).trans (e.component_map f c))⟩
  · rintro ⟨d,hd,x,rfl,h⟩
    obtain ⟨c,rfl⟩ := (e.component X.base.unop).surjective d
    refine ⟨c,(e.marking_approved m ..).mpr hd,x,rfl,(e.component _).injective ?_⟩
    rw [component_map,component_clock]
    exact h

theorem marking_family {δ : Denominators D} {δ' : Denominators (e.site D)} (u : Prop)
    (h : ∀ X, δ'.den X = δ.den ((e.visit D).obj X)) :
    (e.markings m).approvals.family δ' u = e.family (m.approvals.family δ u) := by
  have he (X) : ((e.markings m).approvals.family δ' u).dec X =
      (e.family (m.approvals.family δ u)).dec X := by
    refine Deco.ext (h X) ?_ rfl
    funext S f mask
    exact propext (e.marking_trust m f mask)
  exact (by
    generalize (e.markings m).approvals.family δ' u = P,
      e.family (m.approvals.family δ u) = Q at *
    cases P; cases Q; cases funext he; rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

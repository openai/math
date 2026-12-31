module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Collapse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Native
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Approval

/-!
# Sparkable components (finite locally constant witnesses)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}


open Forms

variable (M : Markings D) {X Y : D.Test}

/-- A compatible component defined on a packet. -/
structure Flare (W : Pre.{1} D) where
  val (X : D.Test) : W.obj X → Component X.base.unop
  res {X Y : D.Test} (f : Y ⟶ X) s :
    (val X s).map (baseMap f).unop = val Y (W.res f s)
  ok (X s) : M.Compatible X (val X s)

/-- Components appearing on some packet. -/
def sparks (X : D.Test) : Set (Component X.base.unop) :=
  {c | ∃ W, Packet W ∧ ∃ r : Flare M W, c ∈ Set.range (r.val X)}

variable {M}

theorem sparks_ok {c} (h : c ∈ sparks M X) : M.Compatible X c := by
  obtain ⟨_,_,r,s,rfl⟩ := h
  exact r.ok _ _

theorem sparks_map (f : Y ⟶ X) {c} (h : c ∈ sparks M X) :
    c.map (baseMap f).unop ∈ sparks M Y := by
  obtain ⟨W,a,r,s,rfl⟩ := h
  exact ⟨W,a,r,_,(r.res _ _).symm⟩

private theorem star_packet : Packet (Pre.star D).up := by
  refine ⟨(Pre.up_sheafy _).mpr Pre.star_sheafy,Unit,inferInstance,
    fun _ => Locally.all fun _ _ => ⟨⟨fun _ => ⟨()⟩,fun _ _ _ _ _ => rfl,
      fun _ _ => Locally.all fun _ _ => ⟨(),rfl⟩⟩⟩⟩

theorem sparks_of {c} (h : c ∈ M.approvals.approved X) : c ∈ sparks M X := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨_,star_packet,⟨fun X _ => r.val X,fun f _ => r.natural f,
    fun X _ => r.compatible X⟩,⟨()⟩,rfl⟩

variable [IsPrest D]

section Maps

variable {D' : Display k} [IsPrest D'] {N : Markings D'}

theorem sparks_pull (v : DisplayMap D D') {c}
    (h : c ∈ sparks N (v.obj X)) :
    c ∈ sparks (fun i => (N i).restrict v) X := by
  obtain ⟨W,a,r,s,rfl⟩ := h
  refine ⟨_,a.scan_pull v.view,
    ⟨fun X => r.val (v.obj X),fun f s => ?_,fun X s => r.ok (v.obj X) s⟩,s,rfl⟩
  have e := r.res (v.map f) s
  rw [v.base_map] at e
  exact e

end Maps

omit [IsPrest D] in
theorem sparks_select [HaveComponent k] {N : Markings D} (j : ℕ ↪ ℕ)
    (le : ∀ i, M (j i) ≤ N i) {c}
    (h : c ∈ sparks M X) : c.select j ∈ sparks N X := by
  obtain ⟨W,a,r,s,rfl⟩ := h
  refine ⟨W,a,⟨fun X s => (r.val X s).select j,
    fun f s => by rw [← Component.select_map,r.res],fun X s i => ?_⟩,s,rfl⟩
  rw [Component.locus_select]; exact (r.ok X s _).trans (le i X)

open Collapse in
theorem sparks_sheet {S : Type} [Finite S] (P : Sheet D S) (M : Markings D)
    (A : P.slices.site.Test) :
    sparks (fun i => (M i).restrict (π P)) A = sparks M ((π P).obj A) := by
  refine Set.Subset.antisymm ?_ (fun _ h => sparks_pull _ h)
  rintro _ ⟨W,a,r,s,rfl⟩
  exact ⟨_,packet a,
    ⟨fun X w => r.val (test P w.1) w.2,
     fun f w => r.res (map P f w.1) w.2,
     fun X w => r.ok (test P w.1) w.2⟩, tag W A s,rfl⟩

section Views
open Opposite
variable [IsPrest E] [HaveComponent k] [HaveComponent l] {e : Retag k l}
  (v : View e D E) (N : Markings E)

abbrev see : Markings D := fun i => (N i).view v

omit [IsPrest D] [IsPrest E] in
private theorem ok_iff (X c) :
    (see v N).Compatible X c ↔ N.Compatible (v.obj X) (e.component _ c) := by
  unfold Markings.Compatible
  simp_rw [e.component_locus]

theorem sparks_view [IsDenseView v] (X c) :
    c ∈ sparks (see v N) X ↔ e.component _ c ∈ sparks N (v.obj X) := by
  constructor
  · rintro ⟨W,a,r,s,rfl⟩
    obtain ⟨V,b,t,m⟩ := a.descend v
    obtain ⟨u,rfl⟩ := (t X).surjective s
    obtain ⟨g,hg⟩ := (v.whiskerLeft_bijective V.psh _ (Component.isSheaf E)).2
      ⟨fun X => ↾fun u => e.component _ (r.val X.unop (t _ u)), by
        intro X Y f
        ext u
        change e.component _ (r.val _ (t _ (V.res (v.map f.unop) u))) =
          Component.map (baseMap (v.map _)).unop (e.component _ _)
        erw [m,← r.res,e.component_map,v.base_map]; rfl⟩
    let val (A : E.Test) : V.obj A → Component A.base.unop := g.app (op A)
    have eq (Y s) : val (v.obj Y) s = e.component _ (r.val Y (t _ s)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg (op Y)) s
    have res {A B} (f : A ⟶ B) s : (val B s).map (baseMap f).unop = val A (V.res f s) :=
      (ConcreteCategory.congr_hom (g.naturality f.op) s).symm
    refine ⟨V,b,⟨val,res,fun A u i => ?_⟩,u,eq X u⟩
    refine Locally.open_le ((v.hit A).mono ?_)
    rintro _ _ ⟨Y,f,h,rfl⟩
    have l := Component.locus_map (baseMap h).unop (val A u) i
    rw [res,eq] at l
    change _ = preimage (baseMap h) _ at l
    rw [baseMap_comp,preimage_comp,preimage_comp,(N i).map h,← l]
    exact fun _ hu => (ok_iff v N ..).mp (r.ok Y (t _ (V.res h u))) i hu
  · rintro ⟨W,a,r,s,h⟩
    refine ⟨_,a.scan_pull v,
      ⟨fun X s => (e.component _).symm (r.val (v.obj X) s),?_,?_⟩,
      s,(e.component _).symm_apply_eq.mpr h⟩
    · intro X Y f s
      apply (e.component _).injective
      rw [e.component_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      have m := r.res (v.map f) s
      rw [v.base_map] at m
      exact m
    · intro X s
      rw [ok_iff,Equiv.apply_symm_apply]
      exact r.ok _ _

end Views
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

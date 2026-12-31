module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Line

/-!
# Central translation

Spinning acts strictly on the gallery of packet representations.
We use the `Track` calculus of arrows with identity matrix representatives
to see the coherence of the sections as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Test

set_option backward.isDefEq.lazyProjDelta false

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

open PIT
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {e : Edict M D ι} (h : e.Bends)


abbrev airs (e : Edict M D ι) := lin e.Packet

open Edict

variable {F G H : Enh (airs e) (airs e)} {f : F ⟶ G}

abbrev ash (X : (airs e).Obj) : e.Packet := X

def Flow (f : F ⟶ G) : Prop :=
  ∀ p, ∃ a : ash (F.ob p) ⟶ ash (G.ob p), Track a ∧ atV f p = (lin.ι e.Packet).map a

lemma Flow.id (F : Enh (airs e) (airs e)) : Flow (𝟙 F) := by
  intro p
  refine ⟨𝟙 _, .cast rfl, ?_⟩
  rw [atV_id, CategoryTheory.Functor.map_id]
  rfl

lemma Flow.comp (x : Flow f) {g : G ⟶ H} (y : Flow g) : Flow (f ≫ g) := by
  intro p
  obtain ⟨a,i,e⟩ := x p
  obtain ⟨b,j,k⟩ := y p
  exact ⟨a ≫ b,i.comp j, by rw [atV_comp,e,k,Functor.map_comp]; rfl⟩

lemma Flow.vertices (x : Flow f) {g : F ⟶ G} (y : Flow g) (p) :
    atV f p = atV g p := by
  obtain ⟨a,i,e⟩ := x p
  obtain ⟨b,j,k⟩ := y p
  rw [e,k,i.uniq j]

lemma Flow.pre (x : Flow f) (H) : Flow (preMap H f) := by
  intro p
  obtain ⟨a,i,j⟩ := x (H.ob p)
  exact ⟨a,i,(atV_preMap ..).trans j⟩

lemma Flow.post (x : Flow f) (d) : Flow (postMap (breeze h d) f) := by
  intro p
  obtain ⟨a,i,j⟩ := x p
  let K := h.toLeans.wind (-d)
  refine ⟨K.map a, i.wind _ _, (atV_postMap ..).trans ?_⟩
  rw [j]
  exact Strict.enh_h_map (lin.map K) ((lin.ι _).map a)

lemma flows {d} (hd : e.head.eff d) {f} (x : Expression (h.push hd) f) :
    Flow f :=
  fun p => ⟨(h.toLeans.fly hd).app _, .fly .., x p⟩

def Smooth (e : Edict M D ι) : Prop :=
  ∀ ⦃F G : Enh (airs e) (airs e)⦄ ⦃f g : F ⟶ G⦄, Flow f → Flow g → f = g

variable {C : DGCat.{0}} (X : Gallery e C) {Y Z Y' Z' : Gallery e C}
  {a : Y ⟶ Z} {d d' d'' : D}

/-- A thin category of trails: arrows connecting translates by
identity-matrix operations, in an article. -/
def Trail (d d' : D) (a : Y ⟶ Z) : Prop :=
  ∃ f : breeze h d ⟶ breeze h d', Flow f ∧ Aligned a (postMap X f)

lemma Trail.identity (d : D) :
    Trail h X d d (𝟙 (X.comp (breeze h d))) :=
  ⟨𝟙 _, .id _, .of_eq (postMap_id ..).symm⟩

variable {X h}

lemma Trail.comp (p : Trail h X d d' a) {b : Z ⟶ Z'} (q : Trail h X d' d'' b) :
    Trail h X d d'' (a ≫ b) := by
  obtain ⟨f,i,j⟩ := p
  obtain ⟨g,u,v⟩ := q
  exact ⟨f ≫ g,i.comp u,(j.comp v).trans (.of_eq (postMap_comp ..).symm)⟩

lemma Trail.unique (s : Smooth e) (p : Trail h X d d' a)
    {b : Y' ⟶ Z'} (q : Trail h X d d' b) :
    Aligned a b := by
  obtain ⟨f,i,j⟩ := p
  obtain ⟨g,u,v⟩ := q
  rw [s i u] at j
  exact j.trans v.symm

lemma Trail.wind (p : Trail h X d d' a) (t) :
    Trail h X (d+t) (d'+t) ((wind h C t).map a) := by
  obtain ⟨f,i,j⟩ := p
  unfold Trail
  rw [breeze_add, breeze_add]
  exact ⟨_,i.pre _,(preMap_aligned (breeze h t) a).symm.trans <|
    (j.pre _).trans (preMap_postMap X _ _)⟩

lemma Trail.after (t) (p : Trail h (X.comp (breeze h t)) d d' a) :
    Trail h X (t+d) (t+d') a := by
  obtain ⟨f,i,j⟩ := p
  unfold Trail
  rw [breeze_add, breeze_add]
  exact ⟨_,i.post h t,j.trans (postMap_postMap ..)⟩

variable (h X) {hd : e.head.eff d} {f : (airs e).eta ⟶ breeze h d}

lemma trail (x : Expression (h.push hd) f) :
    Trail h X 0 d (ray f X) := by
  unfold Trail
  rw [breeze_zero]
  exact ⟨f, flows h hd x, ray_post f X⟩

lemma trail_after (x : Expression (h.push hd) f) (t) :
    Trail h X t (t+d) (ray f (X.comp (breeze h t))) := by
  simpa only [add_zero] using Trail.after (X := X) t (trail h _ x)

lemma trail_wind (x : Expression (h.push hd) f) (t) :
    Trail h X t (t+d) ((wind h C t).map (ray f X)) := by
  rw [add_comm]
  simpa only [zero_add] using (trail h X x).wind t

variable (s : Smooth e)
include s

lemma wind_ray (x : Expression (h.push hd) f) (t) :
    Aligned ((wind h C t).map (ray f X)) (ray f (X.comp (breeze h t))) :=
  Trail.unique s (trail_wind h X x t) (trail_after h X x t)

lemma ray_add (x : Expression (h.push hd) f)
    {h' : e.head.eff d'} {h'' : e.head.eff (d+d')}
    {f' : (airs e).eta ⟶ breeze h d'} {f'' : (airs e).eta ⟶ breeze h (d+d')}
    (x' : Expression (h.push h') f') (x'' : Expression (h.push h'') f'') :
    Aligned (ray f'' X) (ray f X ≫ ray f' ((wind h C d).obj X)) :=
  Trail.unique s (trail h X x'') ((trail h X x).comp (trail_after h X x' d))

lemma ray_zero {h' : e.head.eff 0} {f : (airs e).eta ⟶ breeze h 0}
    (x : Expression (h.push h') f) :
    Aligned (ray f X) (𝟙 X) :=
  (Trail.unique s (trail h X x) (Trail.identity h X 0)).trans
    (.id (by rw [breeze_zero, DGCat.Obj.comp_eta]))

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument

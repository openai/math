module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard.Fresco
public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Paid

/-!
# A glimpse of the limiting scene

Back via a guard. Here an output contract (`Posts`) just says that
reads of the raw glimpse give the announced sky prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard

open Wall Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type*} {B : Type} [Fintype B] [DecidableEq B]
    {g : Rise l B} {Z : Finset ℕ} (G : g.Guard y Z)

lemma viewsOf (v : I → Venue l y) {Z'} (h : Z = Z') :
    (G.watcher v).view.Views Z' := h ▸ G.watcher_views v

variable {D : Diadem g} {U : UFrame I} {a : Badges} {r : Station I l y}

/-- Those meters on a crown rig witnessing announced vertical prices. -/
def glimpse (ha : Z = a.slots) (X : D.Rig) (d : AG.VDivR X.farm.param) (x : Σ i, r.poses a i) : ℝ :=
  letI := D.A.D.action
  let w := G.watcher r.v
  X.M.read X.r D.stamp.t
    (w.back (G.viewsOf _ ha) (g.scene g.base (G.tags r.v0)) x.1 x.2)
    (D.A.D.plaques.diagram (w.label (G.viewsOf _ ha) x.1 x.2)) d



structure Posts (ha : Z = a.slots) (X : D.Rig)
    (m : Ward X.farm (U.Sky (r.poses a))) : Prop where
  depth : m.depth = D.A.depth
  tends (x : U.Sky (r.poses a)) (d : AG.VDivR X.farm.param) :
    Tendsto (G.glimpse ha X d) x.f (𝓝 (m.fee d x))

lemma glimpse_touch (ha : Z = a.slots) (k : Crown D)
    (fit : D.Fits (G.tags r.v0)) (X : D.Rig) (x : Σ i, r.poses a i) :
    ∃ y : X.farm.param.Touch, ∀ d, G.glimpse ha X d x = D.A.depth * y.eval d := by
  let w := G.watcher r.v
  let C := g.scene g.base (G.tags r.v0)
  let := D.A.D.action
  let b := D.A.D.plaques.diagram (w.label (G.viewsOf _ ha) x.1 x.2)
  obtain ⟨z,hz⟩ := Scene.strings_surjective (w.back (G.viewsOf _ ha) C x.1 x.2)
  have cal := k.epoch.cal (D.stamp.active _ _ _ _ fit) X
  obtain ⟨_,hy⟩ := (cal.unique z.pilot b).exists
  refine ⟨hy.touch cal.pos, fun d => ?_⟩
  change X.M.read X.r D.stamp.t (w.back _ C x.1 x.2) b d = _
  rw [← hz, cal.read_spec z hy]
  rfl

lemma Posts.attests {G : g.Guard y Z} {ha : Z = a.slots} {X : D.Rig}
    {m : Ward X.farm (U.Sky (r.poses a))}
    (h : G.Posts ha X m) (k : Crown D) (fit : D.Fits (G.tags r.v0))
    (E : Set (U.Sky (r.poses a))) :
    m.Attests E := by
  intro x _
  refine mem_closure_of_tendsto (tendsto_pi_nhds.mpr (h.tends x)) (.of_forall fun z => ?_)
  obtain ⟨t,ht⟩ := G.glimpse_touch ha k fit X z
  rw [h.depth]
  exact ⟨t,(funext ht).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard


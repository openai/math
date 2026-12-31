module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard.Glimpse
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Gliding to the limiting tags

When tags are close enough to the legal limiting tags, any raw
pose glides to a limit pair through the requested depth in *both*
orientations, giving exactly the reading used in `Guard.Glimpse`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rise

open Wall Filter FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type*} {B : Type} [Fintype B] [DecidableEq B]
    {g : Rise l B} {Z : Finset ℕ} (G : g.Guard y Z)

structure Glide {z z' : g.Tags} (d : ℝ) (x : g.Sites z) (x' : g.Sites z') : Prop where
  synch (i s) : Tags.String.Synch d ((x i).string s) ((x' i).string s)
  rep : (g.scene g.base z).rep (g.scene g.base z') (strings g.base x) = strings g.base x'
  label : label x = label x'

namespace Guard

variable {U : UFrame I} {a : Badges} {r : Station I l y}

lemma glides (ha : Z = a.slots) (hv : r.Valid U a) (d : ℝ) :
    ∀ᶠ i in U.f, ∀ x : g.Sites (G.tags (r.v i)),
      ∃ x' : g.Sites (G.tags r.v0), Glide d x x' := by
  subst Z
  let q (b : B) := g.quake (G.tags r.v0) b
  have op (b) : (q b).Open := by
    dsimp [q]
    rw [G.quake]
    exact (hv.legal _ (G.mem b)).orders
  choose c hc using fun b => (op b).toll
  have tag (t) : ∀ᶠ i in U.f, ∀ b : B,
      TagSynch t (G.tags (r.v i) b) (G.tags r.v0 b) :=
    eventually_all.mpr fun b => eventually_all.mpr (fun j => hv.v _ (G.mem b) j t)
  filter_upwards [eventually_all.mpr fun b => tag (d+c b)] with i hi x
  let C := g.scene g.base (G.tags (r.v i))
  let C' := g.scene g.base (G.tags r.v0)
  let s := C.rep C' (strings g.base x)
  choose x' hx using fun b =>
    ((op b).complete false).2 ⟨s b,(x b).label⟩
  have he : strings g.base x' = s := funext fun b => congrArg Site.string (hx b)
  refine ⟨x', ?_,he.symm,funext fun b => (congrArg Site.label (hx b)).symm⟩
  intro b k
  have hm : C.TagsNear C' (d + c b) := fun _ => hi b _ _
  have hb : Scene.CrossNear (.const (d+c b)) (strings g.base x) (strings g.base x') :=
    he.symm ▸ hm.rep_cross (strings g.base x)
  exact ((hc b).synch (hi b b).symm (x' b) (x b) false k
    ⟨hb.symm.lat b,hb.symm.aux b⟩).symm

lemma glimpse_glides (ha : Z = a.slots)
    {i : I} (x : r.poses a i) {t : ℝ} {x' : g.Sites (G.tags r.v0)}
    (h : Glide t (G.sites ha.subset x) x')
    {D : Diadem g} (X : D.Rig) d :
    letI := D.A.D.action
    G.glimpse ha X d ⟨i,x⟩ =
      X.M.read X.r D.stamp.t (strings g.base x') (D.A.D.plaques.diagram (label x')) d := by
  subst Z
  let := D.A.D.action
  rw [← h.rep, ← h.label, ← watcher_strings, ← watcher_label]
  rfl

end Guard
end OAI.NumberTheory.Langlands.LatticeModifications.Rise


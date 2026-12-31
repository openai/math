module

public import OAI.NumberTheory.Langlands.AG.Thrust
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Grande
public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.AG.Op.Wind.RelativeWind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.ChowPoint
import OAI.NumberTheory.Langlands.AG.GD.Cone
import OAI.NumberTheory.Langlands.AG.SpaceZariski
import OAI.NumberTheory.Langlands.AG.GD.Action.Swing
import OAI.NumberTheory.Langlands.AG.TupleAcyclic

/-!
# Detecting specialization correspondences

The top cycle in raw frames detects the corresponding degree-zero incidence operation
on the `uTrim` presentation (then also the `uAtlas` presentation for a slot;
see `Soot`). This supplies unambiguous passage between
* the incidence cycle including all multiplicities, calculated in raw frames;
* its bivariant operational meaning (which acts even on classes with marked supports).

In particular it avoids trying to remove frames by testing their pullback on Chow
*groups* in lower degrees (which can lose information).
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)

private lemma cover {m l : ℕ} (h : S.Fits m l) [S.Boulevard] :
    ∃ (T : Space R.k) (c : T ⟶ S.atlas l) (a : T ⟶ (S.traffic m).arr),
      ZarSurj (a ≫ (S.traffic m).src) ∧ a ≫ (S.traffic m).tgt = c ≫ S.run h := by
  let b := pb.snd (S.traffic m).tgt (S.seat m)
  refine ⟨_, pb.fst (S.bridge h) b, pb.snd _ b ≫ pb.fst .., ?_, ?_⟩
  · rw [Category.assoc]
    exact (GD.Cone.cover (S.bridge_zar h) _).comp (S.seat_routes m)
  · rw [Category.assoc, pb.condition, ← Category.assoc,
      ← pb.condition, Category.assoc]
    rfl


variable {m l : ℕ} (h : S.Fits m l)

variable [ChowBM R.k] [Biv (Space R.k)] [JetAcyclic R.p R.k R.n R.E]
  [Orientation R.k] [FlatCyclesAPI R.k] [ChowModelAPI R.k]
  [ChowPointAPI R.k] [FiberDimAPI] [ChartDimAPI R.k] [AngleLaw R] [S.Boulevard]

theorem steam {X Z : Space R.k}
    {f : S.uTrim m ⟶ X} {θ : Op f} {d}
    (strong : θ.Strong (-d))
    {g : Z ⟶ S.uTrim m}
    (rep : BRep g)
    (act : (S.traffic m).Action g)
    (wind : Op.Wind (g ≫ f) d)
    {Z' : Space R.k} {i : Z' ⟶ Z} {g' : Z' ⟶ S.atlas l}
    (s : IsPullback i g' g (S.run h))
    {α β : Op g} (ha : α.HasDegree 0) (hb : β.HasDegree 0)
    [NeZero l] [Good (S.atlas l)]
    (image : α.act s ((S.atlasOp l).eval (ptClass R.k)) =
      β.act s ((S.atlasOp l).eval (ptClass R.k))) :
    α = β := by
  have := rep s
  have hs : α.base s = β.base s :=
    ((pt_duality R.k).strong (S.atlas_strong l)).ext (by
      simpa only [Op.base_eval] using image)
  obtain ⟨T,c,a,hcov,ea⟩ := S.cover h
  let G := (S.traffic m)
  let s₁ := pb.isPullback g (a ≫ G.src)
  refine Thrust.ext R.p ha hb strong rep (wind.relBound R.p (rep.comp strong.rep))
    hcov s₁ ?_
  have hs₀ : BAcyclic (R.turn (S.throttle m)).src := by
    unfold throttle
    rw [← Nat.cast_add]
    exact (JetAcyclic.acyclic (Nat.add_pos_left (by exact_mod_cast h.pos : 0 < m) _)).src
  have hs₁ : BAcyclic (R.taxi (S.throttle m)).src := BAcyclic.pi fun _ => hs₀
  have ac : BAcyclic G.src := hs₁.base (pb.isPullback ..)
  rw [← act.base_swing s₁ a rfl rep ac α, ← act.base_swing s₁ a rfl rep ac β]
  obtain ⟨r,s₂,er⟩ := map_pb (act.swingSquare s₁ a rfl) s ea.symm
  have := congrArg (·.base s₂) hs
  simpa only [Op.base_base, er, ← ea] using this

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

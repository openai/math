module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Lustre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark.Peg

/-!
# A lustrous section over Coax gives special shade compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle.Coax

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S}
  {m : ℕ} {M : Model (Layer.plain S m) A.T} {F H : R.Alg}

variable (c : r.Coax M) (p : (1:ℕ∞) ≤ m) (o : r.Spark A) (z : r.Hot) (d : z.a.Mode)

structure Shell (e : EStamp c.g) (w : e.L.val.sheaf.Sec) : Prop where
  shine {F : _} (x : c.U F) : Lustre z.h d e p (o.peg z (c.t.app x))
    (A.T.input.app (c.t.app x)) (c.x.app x) (c.y.app x) (w.eval x)
  lit {F : _} (x : c.U F) : IsRegular (show R.Coord F from c.t.app x) →
    r.Pitched z.h (A.T.input.app (c.t.app x)) (o.peg z (c.t.app x))

variable {c p o z d} [ChartedAPI R.k] (hall : Hall M) (hc : c.Reeds)
include hall hc

lemma lift_edge (a : c.g.arr F) :
    ∃ (H : R.Alg) (b : c.g.arr H), PerfectRing H R.p ∧
      IsRegular (show R.Coord H from c.t.app b.left) ∧
      ∃ f, c.g.arr.map f b = a := by
  obtain ⟨_,x,y,b,hx,hy,pr,_,reg,f,s,t,g⟩ :=
    hc.lift_duet hall hc _ _ _ a.edge.1 a.edge.2
  exact ⟨_,⟨x,y,b,hx,hy⟩,pr,reg,f,GD.Restrict.Arrow.ext s t g⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Shell.shade
    {e : EStamp c.g} {w : e.L.val.sheaf.Sec} (s : c.Shell p o z d e w)
    {k n : ℕ∞} {j : k ≤ m} {T' : Trait r.dst}
    (t : c.Tuned T' k j) (i : n+1 ≤ k) (lo : 1 ≤ n)
    {l : ℕ∞} (kl : k ≤ l) (le : (1:ℕ∞)+R.n ≤ l) (lm : l+2 ≤ m)
    (a : c.g.arr F) (zero : c.t.app a.left = (0 : R.Coord F)) :
    let tc := oldTone z.h d (Actor.lower p a.val.actor)
    let tc' := newTone z.h d (Actor.lower lo (t.send i a))
    have edge : c.g.Edge a a.left a.right := ⟨rfl,rfl⟩
    d.dst tc tc' • (e.L.sheaf.act edge (w.eval a.left)) =
      d.src tc tc' • w.eval a.right := by
  have il : l ≤ m := le_self_add.trans lm
  have pl : 1 ≤ l := le_self_add.trans le
  obtain ⟨H,b,pr,reg,f,rfl⟩ := lift_edge hall hc a
  obtain ⟨v,hv⟩ : ∃ v, c.Thrum T' il b v :=
    (hc.tune (fun _ => t.correspond) hall t.cover lm).sounds b
  have g := (s.shine b.left).forget pl il
  have g' := (s.shine b.right).forget pl il
  rw [← c.base_eq b] at g'
  have hb := (c.haulX b).lower il
  have eb : c.g.Edge b b.left b.right := ⟨rfl,rfl⟩
  have zq : S.inputs.map f (A.T.input.app (c.t.app b.left)) = 0 := by
    rw [← Hom.naturality,← Hom.naturality]

    rw [show c.t.app (c.U.map f b.left) = _ from zero]
    exact A.T.input_zero
  have zz (q : S.inputs H) (hq : S.inputs.map f q = 0) (p) :
      f (core.proj R.p _ (q p)) = 0 :=
    Eq.trans (congrArg (fun g => g.hom (q p)) (core.map_proj R.p f).symm)
      (Eq.trans (congrArg (fun q : S.inputs F => core.proj R.p _ (q p)) hq)
        (map_zero (core.proj R.p _).hom))
  have act := g.compat le eb g' (s.lit b.left reg) (t.correspond _)
    hb.fits hv.2.fits hv.1 hb.act hv.2.act f (zz _ zq _)
  rw [Actor.lower_lower] at act
  rw [((hv.map f).lower kl).send t i,Actor.lower_lower,Actor.lower_lower]

  have eb' : c.g.Edge (c.g.arr.map f b) (c.U.map f b.left) (c.U.map f b.right) :=
    ⟨rfl,rfl⟩
  have dm (a b) : f (d.dst a b) = d.dst (f a) (f b) := by
    unfold TipData.Mode.dst
    split <;> rfl
  have sm (a b) : f (d.src a b) = d.src (f a) (f b) := by
    unfold TipData.Mode.src
    split <;> rfl
  unfold oldTone newTone at act
  dsimp only at act
  rw [dm,sm,S.map_tone,r.dst.map_tone,← Actor.lower_map,← Actor.lower_map] at act
  erw [e.L.sheaf.map_act f eb eb' rfl rfl rfl,w.naturality,w.naturality] at act
  exact act

end Shape.Rattle.Coax

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

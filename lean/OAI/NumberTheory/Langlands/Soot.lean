module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmokeAPI.Smoke

/-! # Recovering a glass operation at the individual slot -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Op

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
    {X Y X' Y' : Space k}
    {f : X ⟶ Y} {a : X' ⟶ X} {b : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {c d : Op f}

private lemma split_detect
    (s : IsPullback a f' f b) (h : ∃ i, i ≫ b = 𝟙 _)
    (e : c.base s = d.base s) : c = d := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,hu,hu'⟩ := s.exists_lift (𝟙 _) (f ≫ i) (by rw [Category.assoc,hi]; rfl)
  have t : IsPullback u f f' i := .of_right (by rw [hu,hi]; exact .id_horiz _) hu' s
  have eq := congrArg (fun r : Op f' => r.base t) e
  simpa only [base_base,hu,hi,base_id] using eq

end OAI.NumberTheory.Langlands.AG.Op

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [SmokeAPI R]

lemma detect (z : r.Hot) {l m : ℕ} [NeZero l] [Good (S.atlas l)]
    (k : S.Fits m l)
    {c d : Op (z.pane m)}
    (hc : c.HasDegree 0) (hd : d.HasDegree 0)
    (h : c.act (pb.isPullback _ (z.study k)) ((S.atlasOp l).eval (ptClass _)) =
      d.act (pb.isPullback _ (z.study k)) ((S.atlasOp l).eval (ptClass _))) :
    c = d := by
  let s := pb.isPullback (z.pane m) (z.chute m)
  let t := pb.isPullback (z.pane m) (z.study k)
  let i : z.optic k ⟶ z.glass m :=
    pb.lift (pb.fst ..) (pb.snd .. ≫ S.run k) t.w
  have u : IsPullback i (pb.snd ..) (pb.snd ..) (S.run k) := .of_right t rfl s
  exact Op.split_detect s (S.slotAs_split _ _ k _)
    (SmokeAPI.glass z k u (hc.base s) (hd.base s)
      (by rw [Op.base_act, Op.base_act]; exact h))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot

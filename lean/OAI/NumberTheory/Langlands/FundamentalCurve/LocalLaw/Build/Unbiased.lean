module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Tape.Forecast
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls

/-!
# Deterministic conditional mean at each book edge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}

private theorem orthogonal {I J : Type} {z : I → ℝ} {W : Edges D I}
    (ok : W.Good z) (gl : W.Glue z)
    (s t : Set I) (hst : (s ∩ t).Subsingleton)
    (f : J → Probe D z) (p : Probe D z)
    (hs : ∀ j, (f j).On s) (ht : p.On t)
    {w : (J → ℝ) → ℝ} (cw : Continuous w)
    {a} (avg : W.mean.expect (W.read p) = a) :
    W.mean.expect (fun x => w (fun j => W.read (f j) x) * (W.read p x - a)) = 0 := by
  classical
  let g (j : Option J) (x y : W.space) :=
    j.elim (-W.read p y) (fun i => W.read (f i) x)
  let l j x := g j x x
  let r j (q : W.space × W.space) := g j q.1 q.2
  have cl j : Continuous (l j) := by
    cases j
    · exact (ok.continuous p).neg
    · exact ok.continuous _
  have cr j : Continuous (r j) := by
    cases j
    · exact (ok.continuous p).neg.comp continuous_snd
    · exact (ok.continuous _).comp continuous_fst
  have law : SameCalls W.mean (W.mean.prod W.mean) l r := by
    intro ι _ u c
    let m i := u i ≠ none
    have pick : ∀ i : Subtype m, ∃ j, u i = some j := by
      rintro ⟨i,h⟩
      exact Option.ne_none_iff_exists'.mp h
    choose j hj using pick
    have neg (i : {i // ¬ m i}) : u i = none := not_not.mp i.property
    have e (x y) : (∑ i, g (u i) x y) =
        (∑ i, W.read (f (j i)) x) - ∑ _ : {i // ¬ m i}, W.read p y := by
      rw [← Fintype.sum_subtype_add_sum_subtype m]
      simp_rw [hj,neg]
      simp [g,sub_eq_add_neg]
    rw [Mean.expect_prod _ _ (f := fun y => max (c - ∑ i, r (u i) y) 0)
      ((continuous_const.sub
      (continuous_finsetSum _ fun i _ => cr (u i))).max continuous_const)]
    simp only [l,r,e]
    exact gl s t hst (fun i => f (j i)) (fun _ => p) (fun i => hs _) (fun _ => ht) _

  have ct : Continuous fun y : Option J → ℝ =>
      w (fun j => y (some j)) * (-y none - a) :=
    (cw.comp (continuous_pi fun _ => continuous_apply _)).mul
      ((continuous_apply _).neg.sub continuous_const)
  have e := law.comp cl cr ct
  simp [l,r,g] at e
  rw [e, Mean.expect_prod_mul _ _
    (f := fun x => w (fun j => W.read (f j) x)) (g := fun x => W.read p x - a)
    (cw.comp (continuous_pi fun j => ok.continuous (f j)))
    ((ok.continuous p).sub continuous_const)]
  simp [Mean.expect_sub, avg]


abbrev Early (B : Book D) (n : ℕ) := {k : B.K // (B.stage k).val < n}

namespace Tape

variable [Finite B.I]

theorem orthogonal_at (T : Tape E B) (ok : E.Ordinary)
    (k : B.K) {z} (hz : z ∈ B.zone)
    {w : (Early B (B.stage k) → ℝ) → ℝ} (cw : Continuous w)
    {a} (avg : avgTest (z (B.src k)) (z (B.dst k)) (B.f k) = a) :
    B.mean.expect (fun x => w (fun j => B.read j.val z x) * (B.read k z x - a)) = 0 := by
  let y := z ∘ B.cluster
  have hy (i) : 0 < y i := T.positive _ hz _
  let W := E.atPrice y
  have hW : W.Good y := ok.good _ hy
  let p (j) : Probe D y :=
    ⟨B.i j,B.j j,B.f j,T.rep.distinct j,T.rep.test j z hz⟩
  have law : SameCalls B.mean W.mean (fun j => B.read j z) (fun j => W.read (p j)) := by
    intro _ _ f c
    exact T.rep.calls _ hz (Function.Embedding.refl _) (fun i => ⟨f i,_,_,rfl,rfl⟩) c
  have c (j) : Continuous (B.read j z) :=
    (T.rep.continuous j).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hz,trivial⟩)
  have test : Continuous (fun q : B.K → ℝ => w (fun j => q j.val) * (q k - a)) :=
    (cw.comp (continuous_pi fun _ => continuous_apply _)).mul
      ((continuous_apply _).sub continuous_const)

  refine (law.comp c (fun _ => hW.continuous _) test).trans ?_
  let s := {i | B.cluster i < B.stage k}
  let t : Set B.I := {B.i k, B.j k}
  have x : ∀ i ∈ s ∩ t, ∀ j ∈ s ∩ t, i = j := by
    have disj (i : B.i k ∈ s) (j : B.j k ∈ s) : False :=
      (lt_irrefl _) (max_lt (show B.src k < B.stage k from i)
        (show B.dst k < B.stage k from j))
    rintro _ ⟨i, rfl | (rfl : _ = _)⟩ _ ⟨j, rfl | (rfl : _ = _)⟩
    · rfl
    · exact (disj i j).elim
    · exact (disj j i).elim
    · rfl
  refine orthogonal hW (ok.glue _ hy) s t x (fun j : Early B (B.stage k) => p j) (p k)
    ?_ ⟨.inl rfl,.inr rfl⟩ cw ((ok.avg _ hy (p k)).trans avg)
  rintro ⟨j,hj⟩
  change max (B.src j) (B.dst j) < B.stage k at hj
  exact max_lt_iff.mp hj

end Tape
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

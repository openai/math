module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Twine
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet

/-!
# Stitching a fleet quote
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}

open UL Filter Topology

namespace Fleet
variable {m n : ℕ}

omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
private theorem sum_continuous {Y : Type} [TopologicalSpace Y]
    {f : Y → B.K → B.space → ℝ} {x : Y → B.space} (l : List (Tag B m))
    (h : ∀ k, Continuous (fun y => f y k (x y))) :
    Continuous (fun y => sum (f y) l (x y)) := by
  induction l with
  | nil => exact continuous_const
  | cons t _ ih => exact ((h t.k).const_mul t.scale).add ih

omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
private theorem sum_congr {f g : B.K → B.space → ℝ} {x}
    (h : ∀ k, f k x = g k x) (l : List (Tag B m)) :
    sum f l x = sum g l x := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change t.scale * f t.k x + _ = t.scale * g t.k x + _
    exact congrArg₂ _ (congrArg _ (h _)) ih

theorem stitch_quotes (G : Fleet B n) (T : Tape E B) (s)
    (i : Fin B.n) {z} (hz : z ∈ B.zone)
    {q : (B.space → ℝ) → (B.space → ℝ) → G.Pos}
    (tw : Twine B.mean (T.price s i) G.u q)
    (fix : ∀ t ∈ Icc (B.lo i) (B.hi i), ∃ o, ∃ C : G.Port o,
      (∀ k, Reads C (G.action o k)
        (k.val (T.echo s i.val (Function.update z i t)))) ∧
      ∀ f, Shape (T.price s i) f → Names C (q (fun _ => t) f) f) :
    G.Quotes (q (T.price s i) 0) (T.echo s (i.val+1) z) := by
  refine quotes_of_limit (fun t => (T.ce _ _ _ hz).const_mul _) ?_
  intro l c
  let e t := T.echo s i.val (Function.update z i t)
  let S t := sum (e t) l
  have curve : Curve (T.price s i) (B.lo i) (B.hi i) S :=
    ⟨T.cp s i,T.range s i,sum_continuous l (T.sweep s i hz).2⟩
  have p : sum (T.echo s (i.val+1) z) l = fun x => S (T.price s i x) x := by
    funext x
    exact (sum_congr (fun k => T.change s i z k x) l).symm
  rw [p]
  refine tw.pays _ (T.rep.positive i).le curve ?_ (G.joint_stationary l) ?_ c
  · intro t ht
    obtain ⟨o,C,r,-⟩ := fix t ht
    exact (reads_joint r l).nonneg
  · intro t ht f hf
    obtain ⟨o,C,r,k⟩ := fix t ht
    exact (k f hf).cross (k _ .zero) (reads_joint r l)


omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
theorem Wire.twine {F : Fleet B m} {G : Fleet B n} (W : Wire F G)
    {p : B.space → ℝ} {q : (B.space → ℝ) → (B.space → ℝ) → F.Pos}
    (tw : Twine B.mean p F.u q) :
    Twine B.mean p G.u (fun u f => W.apply (q u f)) where
  gaps v f g := W.gaps (tw.gaps v f g)
  move b {v w y f g h} hv hf hw hg hy hh k := by
    have e : W.apply (fun i => b.pos (q v f i) (q w g i)) =
        fun j => b.pos (W.apply (q v f) j) (W.apply (q w g) j) := by
      funext j
      cases b
      · exact (W.pad j).sup ..
      · exact (W.pad j).inf ..
      · exact (W.pad j).blends ..
      · exact (W.pad j).rolls ..
    rw [← e]
    exact W.approx (tw.move b hv hf hw hg hy hh k)

end Fleet
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

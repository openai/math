module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet.Broadcast
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet.Portable
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet.EchoStitch

/-!
# Induction step for the broadcast invariant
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

variable {T : Tape E B} {i : Fin B.n}
  {F : Fleet B i.val} {G : Fleet B (i.val+1)}
  {R : F.Rates} {o : Side → F.Pos}

omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
private theorem Wire.approx2 {H : Fleet B n} (W : Wire G H) (V : Wire F G)
    {x : F.Pos} {y} (h : Approx G.u (V.apply x) y) :
    Approx H.u ((V.trans W).apply x) (W.apply y) := by
  rw [show (V.trans W).apply x = W.apply (V.apply x) from rfl]
  exact W.approx h

theorem Broadcast.next (h : F.Broadcast T R o) (S : F.Show T o)
    (R' : G.Rates)
    (q : Side → (B.space → ℝ) → (B.space → ℝ) → G.Pos)
    (tw : ∀ s, Twine B.mean (T.price s i) G.u (q s))
    (chord : let x := fun s => q s (T.price s i) 0
             Chord G.u T.t (x .l) (x .m) (x .r))
    (wire : ∀ s, ∀ t ∈ Icc (B.lo i) (B.hi i), ∃ V : Wire F G,
      (∀ z ∈ B.zone, z i = t → Approx G.u (V.apply (R z)) (R' z)) ∧
      (∀ f, Shape (T.price s i) f → ∀ x, Names (S.chart s) x f →
        Approx G.u (V.apply x) (q s (fun _ => t) f))) :
    G.Broadcast T R' (fun s => q s (T.price s i) 0) where
  chord := chord
  sends {n H} W z hz det s := by
    apply H.stitch_quotes T s i hz (W.twine (tw s))
    intro t ht
    obtain ⟨V,vdet, vmap⟩ := wire s t ht
    let y := Function.update z i t
    have hy : y ∈ B.zone := Tape.update i hz ht
    have old : H.Quotes ((V.trans W).apply (o s)) (T.echo s i.val y) := by
      refine h.sends _ _ hy ?_ s

      intro u hu hu'
      have ui : u i = t := (hu' i le_rfl).trans (Function.update_self ..)
      have uz : ∀ j : Fin B.n, i.val+1 ≤ j.val → u j = z j :=
        fun j e => (hu' j ((show i.val < j.val from e).le)).trans
          (Function.update_of_ne (ne_of_gt (show i < j from e)) ..)
      exact (det u hu uz).change (W.approx2 V (vdet _ hu ui)).symm
    obtain ⟨C,c⟩ := old
    refine ⟨_,C,c,?_⟩
    intro f pf
    obtain ⟨x,r⟩ := price T F (o s) s i le_rfl pf.pl
    refine (r (V.trans W) C ?_).change (W.approx2 V (vmap f pf x (r.names (S.read s))))
    intro j
    rw [Tag.val, ← T.early s j.early hy]
    exact c _

end Fleet
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

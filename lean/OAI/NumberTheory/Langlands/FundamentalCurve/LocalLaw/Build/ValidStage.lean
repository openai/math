module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BoxCost

/-!
# Cut-level version of comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type}

/-- Unclipped version. -/
structure Legal {L : Type} [Lattice L] [Ranked L]
    (x : L) (A : Label D I → RMap L) : Prop where
  mono (p q : Label D I) (hi : p.i = q.i) (hj : p.j = q.j) (hf : p.f ≤ q.f) :
    (A p).pre x ≤ (A q).pre x
  zero (p : Label D I) (hf : p.f = 0) : (A p).pre x = x
  rev (p : Label D I) : (A p.rev).pre x = (A p).pre x
  add (i j) (f g : D → ℝ) (hf hg hsum) :
    (A ⟨i,j,f+g,hsum⟩).pre x = (A ⟨i,j,f,hf⟩ * A ⟨i,j,g,hg⟩).pre x
  triangle (p q r : Label D I) (hi : p.i = r.i) (hj : p.j = q.i) (hk : q.j = r.j)
    (h : ∀ a ∈ tsupport p.f, ∀ b ∈ tsupport q.f,
      p.f a < r.f (a*b) ∧ q.f b < scale a * r.f (a*b)) (n : ℕ) (y : L)
    (hle : ∀ l : Fin (n+1), y ≤ (A p ^ l.val * A q ^ (n-l.val)).pre x) :
    y ≤ (A r ^ (n+1)).pre x


theorem Ground.clip_pow (G : Ground) (R : RMap G.L) (n : ℕ) :
    G.clip (R^n) = (G.clip R)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, G.clip_mul,ih,pow_succ]

theorem valid_stage {G : Ground} {o : Flag G} {A : Label D I → RMap G.L}
    (comm : ∀ p q, Commute (A p) (A q)) (v : ∀ t, Legal (o.cut t) A) :
    Valid o (fun p => G.clip (A p)) where
  stationary _ := G.stationary _
  commute p q := by
    unfold Commute SemiconjBy
    rw [← G.clip_mul, ← G.clip_mul, (comm p q).eq]
  mono p q hi hj hf y := Flag.le_iff.mpr fun t => by
    rw [Ground.cut_pre, Ground.cut_pre]
    exact inf_le_inf ((v t).mono p q hi hj hf) le_rfl
  zero p hf y := Flag.eq fun t => by simp [(v t).zero p hf]
  rev p y := Flag.eq fun t => by simp [(v t).rev p]
  add _ _ _ _ _ _ _ y := Flag.eq fun t => by
    rw [← G.clip_mul, Ground.cut_pre,Ground.cut_pre]
    exact congrArg (· ⊓ y.cut t) ((v t).add _ _ _ _ _ _ _)
  triangle p q r hi hj hk h n y x k := by
    simp only [← G.clip_pow, ← G.clip_mul, Flag.le_iff, Ground.cut_pre] at k ⊢
    intro t
    exact le_inf ((v t).triangle p q r hi hj hk h n (x.cut t)
        (fun l => (k l t).trans inf_le_left))
      ((k 0 t).trans inf_le_right)


namespace Family
variable [Fintype I] (F : Family D) (w : Vec I)

theorem legal (s) : Legal ((F.box w).cube.cut s) (F.box w).test :=
  let v := F.good.comparison _ w.pos s
  ⟨v.mono,v.zero,v.rev,v.add,
    fun p q r i j k h n _ g => (le_iInf g).trans (v.triangle p q r i j k h n)⟩

theorem valid (z) : Valid (F.cost w z) (F.act w) :=
  valid_stage (F.box w).commute (fun _ => F.legal w _)

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

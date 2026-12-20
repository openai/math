module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Crown

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

variable {K : Type} [Field K] {R : Stage K}

namespace Crown

variable {L : ℕ}

/-- Prefix encoder assurances, at one test. -/
structure Prefix (m : ℕ) (g : ℝ) (ϖ : K) (tint : Fin L → K)
    (x p : Fin L → R.A) (y : R.A) : Prop where
  track (T : R.Track) (o : R.Point) :
    (∀ i, T.Window 1 (log o.r - log L) (exp (-4*g)) (x i)) →
    (∀ i, T.On 0 (p i)) →
    T.port m o.r (o.e y)
  specialize (h : R.Hue) (cmp : ∀ i, h.Like (x i) (tint i • p i)) :
    ∃ u : Fin L → R.A, (∀ i, Pure L (p i) (u i)) ∧ h.Like y (∑ i, ϖ^i.val • u i)

namespace Prefix

variable {m : ℕ} {g : ℝ} {ϖ : K} {tint : Fin L → K}

lemma of_rows (hm : m ≤ L) {η : ℝ} (e : 4*η*L ≤ exp (-4*g)) {coeff : Fin L → K}
    (factor : ∀ i, coeff i * tint i ^ m = ϖ ^ i.val)
    {x p : Fin L → R.A} {u : Fin L → ℕ → R.A}
    (hu : ∀ i, Row L η (x i) (p i) (u i)) :
    Prefix m g ϖ tint x p (∑ i, coeff i • u i m) where
  track T o hx hp := by
    simp only [map_sum,map_smul]
    refine Port.sum _ (fun i _ => T.scalar _ _ ?_ _)
    exact (hu i).track T _ _ (hx i) (hp i) m hm o (by cash)
  specialize h cmp := by
    refine ⟨fun i => u i 0,fun i => (hu i).pure,Hue.Like.sum ?_⟩
    intro i _
    simpa only [smul_smul,factor] using
      ((hu i).specialize h _ (cmp i) m hm).smul (coeff i)

variable {x p : Fin L → R.A} {y : R.A}

lemma quiet (c : Prefix m g ϖ tint x p y) (h : R.Hue) (cmp : ∀ i, h.Like (x i) (tint i • p i))
    (hp : ∀ i, h.ink.On (p i)) : h.ink.On y := by
  obtain ⟨u,pu,e⟩ := c.specialize h cmp
  exact e.ink (Port.On.sum (fun i _ =>
    ((pu i).quiet h (hp i)).smul h.ideal.scalar _))

end Prefix
end Crown

namespace Stage.Layers

variable {B : R.Layers} {ϖ : K} {h : R.Hue}

/-- Test at 2; additional layer laws in presence of noise ideal. -/
structure Decode (B : R.Layers) (h : R.Hue) (ϖ : K) : Prop where
  quiet {x : R.A} : B.port 0 x → h.ink x → ∀ n, B.port n x
  step n x : B.port 0 x → (B.port (n+1) (ϖ • x) ↔ B.port n x)

namespace Decode

variable {x y : R.A} {n : ℕ}

lemma transfer (d : B.Decode h ϖ) (hx : B.Level n x) (hy : B.Level 0 y)
    (e : h.Like y x) : B.Level n y := by
  have := hy.sub (hx.lower (Nat.zero_le _))
  have hh : B.Level n (y-x) := fun p => d.quiet (this p) (e p) n
  simpa only [sub_add_cancel] using hh.add hx

lemma raise (d : B.Decode h ϖ) (hx : B.Level n x) :
    B.Level (n+1) (ϖ • x) := by
  intro o; rw [map_smul]
  exact (d.step n _ (hx.lower (Nat.zero_le _) o)).mpr (hx o)

lemma power (d : B.Decode h ϖ) (k : ℕ) (hx : B.Level n x) :
    B.Level (n+k) (ϖ^k • x) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',mul_smul]; exact d.raise ih

lemma unpower (d : B.Decode h ϖ) (hx : B.Level 0 x) (k : ℕ)
    (g : B.Level (n+k) (ϖ^k • x)) : B.Level n x := by
  induction k with
  | zero => simpa using g
  | succ k ih =>
    rw [pow_succ',mul_smul] at g
    have f := (d.power k hx).lower (Nat.zero_le _)
    apply ih; intro o
    exact (d.step _ _ (f o)).mp (by rw [← map_smul]; exact g o)

open Crown

variable {L : ℕ} {u p : Fin L → R.A}


lemma recover (d : B.Decode h ϖ) (pure : ∀ i, Pure L (p i) (u i))
    (bits : ∀ i, B.Level 0 (p i))
    (paid : B.Level (L*n) (∑ i, ϖ^i.val • u i)) : ∀ i, B.Level n (p i) := by
  induction n with
  | zero => exact bits
  | succ n ih =>
    have prev := ih (paid.lower (by cash))
    intro i
    induction i using WellFoundedLT.induction with
    | ind i rec =>
      have hp j := (pure j).level B n (prev j)
      have paid' := paid.lower (show L*n+1+i.val ≤ L*(n+1) by cash)
      have other : B.Level (L*n+1+i.val)
          (∑ j ∈ Finset.univ.erase i, ϖ^j.val • u j) := by
        apply Level.sum
        intro j hj
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with e|e
        · exact (d.power j.val ((pure j).level B _ (rec j e))).lower (by cash)
        · exact (d.power j.val (hp j)).lower (by cash)
      apply (pure i).next B n (prev i)
      refine d.unpower ((hp i).lower (Nat.zero_le _)) i.val ?_
      have c := paid'.sub other
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at c

end Decode
end Stage.Layers

namespace Crown

variable {m L : ℕ} {g : ℝ} {ϖ : K} {tint : Fin L → K}

lemma Prefix.decode {x p : Fin L → R.A} {y b : R.A} (c : Prefix m g ϖ tint x p y)
    {B : R.Layers} {h : R.Hue} (d : B.Decode h ϖ)
    (cmp : ∀ i, h.Like (x i) (tint i • p i))
    (bits : ∀ i, B.Level 0 (p i))
    (e : h.Like y b) {n : ℕ} (hb : B.Level (L*n) b) :
    ∀ i, B.Level n (p i) := by
  obtain ⟨u,pu,t⟩ := c.specialize h cmp
  apply d.recover pu bits
  exact d.transfer hb (Layers.Level.sum (fun i _ =>
    (d.power i.val ((pu i).level B _ (bits i))).lower (Nat.zero_le _))) (t.symm.trans e)

open Encoder Game

def budget (C W : ℝ) := 16*C + W + 1

/-- Realization. Writing in wide mode for simplicity. -/
theorem code (G : Game K) [G.Live] {C w W : ℝ} (fuel : Fuel (.wide (K := K)) C)
    (hg : 32 ≤ g) (hm : m ≤ L) (dyadic : ∃ k : ℕ, L = 2^k)
    (hW : 0 ≤ W)
    (factor : ∀ i : Fin L, ∃ c, c * tint i ^ m = ϖ ^ i.val ∧
      Zoom.Bound .wide (L*W) c)
    {x p : Fin L → G.Signal} (hx : ∀ i, Width .wide w (x i)) (hp : ∀ i, Width .wide w (p i)) :
    G.Get (g+1) (fun U => ∃ y,
      Width .wide (L*w + budget C W * L * (g+log L)) y ∧
      ∀ v ∈ U, Prefix m g ϖ tint (fun i => v.e (x i)) (fun i => v.e (p i)) (v.e y)) := by
  choose c f hc using factor
  have hl : 1 ≤ L := by obtain ⟨k,rfl⟩ := dyadic; exact Nat.one_le_pow _ _ (by decide)
  have log := log_nonneg (show 1 ≤ (L:ℝ) by exact_mod_cast hl)
  let t := 8*(g+Real.log L)
  have ht : 32 ≤ t := by unfold t; cash
  refine Win.weaken ((Win.batch (fun i =>
    make G fuel (hx i) (hp i) ht L dyadic)).map ?_) ?_
  · intro U h
    choose u hu row using h
    refine ⟨∑ i, c i • u i m, Width.sum (fun i _ => (hu i m hm).smul (hc i)) ?_,
      fun v hv => ?_⟩
    · rw [Finset.card_univ,Fintype.card_fin, ← log_le_iff_le_exp (by positivity)]
      cash only [hl,log,hg,hW,fuel.big] unfold [t,budget]
    · simp only [map_sum,map_smul]
      refine Prefix.of_rows hm ?_ f (fun i => row i v hv)
      lcash only [hl,hg] unfold [t]
  · rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    lcash only [hl,hg] unfold [t]

end Crown
end OAI.NumberTheory.RankCircuits.Sharp

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Rate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Start
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Entering the competition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology
open Real (exp)
variable {t : Terrain} {R : Type} [CommRing R] {k : ℕ} {d : Desk t}

namespace Chamber
variable {q r : ℝ} {C : Chamber R k d.F.Single} {c : Nat.Primes → ℤ → R}

lemma enter (h : C.Loaded d c r) (rich : d.Rich) (hq : 0 < q) :
    (C.scale √q).Seed r q ∧
      (⟨C.scale √q,0⟩ : Blade R k d).Sharp c r Set.univ q (0*q) := by
  have tr : (√q)^2 * (1:ℝ) = q := by rw [mul_one, Real.sq_sqrt hq.le]
  have p : 0 < √q := by positivity
  have g : (C.scale √q).Sound r q := by simpa only [tr] using h.sound.scale p.le
  rw [zero_mul]
  refine ⟨by simpa only [tr] using h.seed.scale p, ?_⟩
  refine ⟨g,h.play.scale rich _,FlatKey.zero,Biscore.comm_zero _,Biscore.comm_zero _,
    fun _ => Biscore.comm_zero _, Bell.zero, ?_, ?_⟩
  · intro A _
    simpa using g.X_bell A
  · intro v _
    obtain ⟨_,s,a,b⟩ := h.snap v
    exact ⟨_,s.scale _, by simpa only [tr] using a.scale p.le,
      b.scale rich _, Biscore.comm_zero _, Biscore.comm_zero _⟩

private lemma Play.start (h : C.Play d c) (r q e) : d.Horiz (C.start r q e) := by
  obtain ⟨p,a⟩ := h.H.lift
  obtain ⟨p',b⟩ := (h.X (block {.z,.j})).lift
  rw [Chamber.start,peak, ← a, ← b,Biscore.push_pos,Biscore.push_pos, ← RankHom.mapScore_add]
  exact ⟨_,rfl⟩

lemma goal (C : Chamber R k d.F.Single) (q e) :
    (⟨C,0⟩ : Blade R k d).goal q e (0*q) = C.test q 0 (e*q) := by
  simp [Blade.goal,Score.zero_def, Score.ge_constant]

end Chamber

variable [Finite R] [Nontrivial R] (Q : Quest t R)

lemma Quest.enter : Q.Can (Q.r + 2) := by
  intro m e he he'
  obtain ⟨k,hk,W,hW,d,C,hC⟩ := Q.seeds m
  let q (i : ℕ) : ℝ := i+1
  have tend : Tendsto q late atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop)
  have p (i) : 0 < q i := by unfold q; positivity
  let x (i) : Blade R k d.toDesk := ⟨C.scale √(q i),0⟩
  let w (i) := (x i).C.start Q.r (q i) e
  have ent (i) := Chamber.enter hC ((Q.world W hW).rich d) (p i)
  have mass : ∀ᶠ i in late, price (Q.r+2) (q i) ≤ rk (w i) := by
    filter_upwards [tend.eventually
      (Chamber.start_large R k (Nat.cast_nonneg Q.r) he he')] with i h
    exact h _ d.F.len_one (ent i).1

  refine ⟨⟨W,hW,k,Set.univ,by simpa using hk,0,0,q,p,tend,fun _ => d,
    x,fun i => (ent i).2,w,fun i => (ent i).2.play.start ..,by simpa,?_⟩⟩
  have dec : Tendsto (fun i => Chamber.count R k * exp (-(e^2/8*q i))) late (𝓝 0) := by
    have d := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tend.const_mul_atTop (show 0 < e^2/8 by positivity)))
    simpa using d.const_mul (Chamber.count R k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dec
  · exact Eventually.of_forall fun _ => div_nonneg (gap_nonneg ..) (rk_nonneg _)

  filter_upwards [mass] with i mi
  rw [div_le_iff₀ ((price_pos ..).trans_le mi), show (x i).goal _ _ _ = _
    from Chamber.goal ..]
  refine (Chamber.start_gap d.F.len_one (ent i).2.sound (ent i).1 he (p i).le).trans ?_
  rw [mul_assoc,mul_comm _ (rk (w i))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mi (by positivity))
    (by unfold Chamber.count; positivity)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

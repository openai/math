module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Kit.Exposure

/-!
# Probe exposure

Auxiliary variable u drives a hidden shift by Bu. For upper bounds u
is arbitrary; for lower bounds u injective with small exact doubling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
open Real ArithmeticGeometry.Langlands.Pack Digit
open scoped Pointwise

variable [HAPI] {Ω α β : Type} {r c f : ℕ}

/-- If X together with v recovers a uniform pair up to entropy loss. -/
lemma conditional_lower [HProd] [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β]
    (e : Ω ≃ β × α) (v : Ω → ℝ) (X : Ω → α) (fee : ℝ)
    (h : (FinLaw.unif Ω).entropy id ≤
      (FinLaw.unif Ω).entropy (fun x => (v x,X x)) + fee) :
    log (Fintype.card β) ≤ (FinLaw.unif Ω).condEntropy v X + fee := by
  obtain ⟨⟨b,a⟩⟩ := (inferInstance : Nonempty Ω).map e
  have := Nonempty.intro a
  have := Nonempty.intro b
  have hα : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hβ : 0 < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [HProd.full,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at h
  have hc : (FinLaw.unif Ω).entropy X ≤ log (Fintype.card α) :=
    HAPI.card _ Finset.univ (by simp) (by rw [Finset.card_univ,exp_log (by positivity)])
  unfold FinLaw.condEntropy
  linarith only [hc,h]

namespace Kit
variable (k : Kit r c f)
variable {A B : Fin r → ℝ} {a : ℝ}

lemma close_replace (p : FinLaw Ω) (v : Ω → ℝ)
    (ha : ∀ x, |(A ⬝ᵥ B - a) * v x| ≤ 2 * exp (k.R.J - k.prec)) :
    Close k.R p (N (c+f)) 1 (fun x => (A ⬝ᵥ B) * v x) (fun x => a * v x) := by
  apply Close.bound
  intro x
  rw [← sub_mul, abs_mul, abs_of_pos (N_pos _)]
  calc
    _ ≤ exp (k.prec+1) * (exp 2 * exp (k.R.J - k.prec)) :=
      mul_le_mul k.scales.full' ((ha x).trans (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 2]) (exp_pos _).le)) (abs_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      have h := k.R.cost_step 0
      rw [k.R.cost_zero] at h
      rw [← exp_add,← exp_add,Rate.size,exp_le_exp]
      linarith [k.R.base16]

lemma motion (p : FinLaw Ω) (X : Ω → Word r c f) (K : Ω → α)
    (F : α → Word r c f) (v z : Ω → ℝ)
    (hA : ∀ i, |A i| ≤ k.R.size 0)
    (ha : ∀ x, |(A ⬝ᵥ B - a) * v x| ≤ 2 * exp (k.R.J - k.prec))
    (hz : ∀ x, z x ∈ k.hull 2)
    (hd : Close k.R p (N (c+f)) 30 (fun x => Cell.val (X x).1 - Cell.val (F (K x)).1) z)

    (hy : ∀ i, Close k.R p (N (c+f)) 30
      (fun x => Cell.val ((X x).2 i) - Cell.val ((F (K x)).2 i)) (fun x => B i * v x)) :
    k.Script p (fun x => k.S.high A (X x)) K a v := by
  let Y x := F (K x)
  let R (x : Word r c f) i := Cell.val (x.2 i)
  refine k.script p (fun x => (highPerm A (X x)).1) K a v z
    (fun y => (highPerm A (F y)).1) hz ?_
  have hdot : Close k.R p (N (c+f)) 32
      (fun x => A ⬝ᵥ (R (X x) - R (Y x))) (fun x => (A ⬝ᵥ B) * v x) := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    exact Close.sum (by simp) fun i => (hy i).mul (hA i)
  have h := ((close_high k.R p hA X).sub (close_high k.R p hA Y)).add
    (hd.add (hdot.trans (k.close_replace p v ha)))
  refine (h.also ?_).up (by decide)
  intro x
  rw [dotProduct_sub]
  unfold R Y
  ring

variable {P : Type}

def base (B : Fin r → ℝ) (b : ℝ) (y : Word r c f) : Word r c f :=
  (y.1, y.2 + fun i => Cell.floor c f (B i * b))

lemma sliding (p : FinLaw (Word r c f × P)) (u : P → ℝ) (b : P)
    (hA : ∀ i, |A i| ≤ k.R.size 0)
    (hu : ∀ i x, |B i * u x| ≤ k.R.size 0)
    (ha : ∀ x, |(A ⬝ᵥ B - a) * u x| ≤ exp (k.R.J - k.prec)) :
    k.Script p (fun x => k.S.high A x.1) (probe B u) a (fun x => u x.2 - u b) := by
  refine k.motion p Prod.fst _ (base B (u b)) _ (fun _ => 0) hA (B := B)
    ?_ (fun _ => k.zero _) ?_ ?_
  · intro x
    rw [mul_sub]
    refine (abs_sub _ _).trans ?_
    linarith only [ha x.2,ha b]
  · exact Close.bound (by simp [probe,base,k.R.size_nn])
  intro i
  let Y (x : Word r c f × P) := (probe B u x).2 i
  let D t := Cell.floor c f (B i * u t)
  have hy := (close_cell_sub k.R p (fun x => x.1.2 i) (fun x => D x.2)).symm
  have hb := (close_cell_add k.R p Y (fun _ => D b)).symm

  have hd := (close_cell_floor k.R p c f (fun x => hu i x.2)).sub
    (close_cell_floor k.R p c f (fun _ => hu i b))
  refine (((hy.add hb).add hd).also ?_).up (by decide)
  intro x
  simp only [base,Y,probe,D,Pi.sub_apply,Pi.add_apply]
  ring

theorem probeTests [HProd] [Fintype P] [Nonempty P] (u : P → ℝ)
    (hA : ∀ i, |A i| ≤ k.R.size 0)
    (hu : ∀ i x, |B i * u x| ≤ k.R.size 0)
    (ha : ∀ x, |(A ⬝ᵥ B - a) * u x| ≤ exp (k.R.J - k.prec))
    {err} (he : k.R.cost 44 ≤ err) :
    ProbeTests k.S k.W k.prec err A B a u := by
  obtain ⟨b⟩ := (inferInstance : Nonempty P)
  let p := FinLaw.unif (Word r c f × P)
  let v (x : Word r c f × P) := u x.2 - u b
  let G := probe (c := c) (f := f) B u
  have hs : k.Script p (fun x => k.S.high A x.1) G a v :=
    k.sliding p u b hA hu ha
  refine ⟨fun hD h => hs.predict (fun _ => Set.sub_mem_sub (hD _) (hD _)) h he, ?_⟩
  intro hinj D hD t ht z hz
  have hl : log (Fintype.card P) ≤ p.condEntropy v G + 0 := by
    refine conditional_lower ((probePerm B u).trans (Equiv.prodComm ..)) _ _ _ ?_
    rw [add_zero]
    apply HAPI.mono
    intro x y hv
    obtain ⟨hxy,hg⟩ := Prod.mk.inj hv

    exact (probePerm B u).injective (Prod.ext hg (hinj (sub_left_inj.mp hxy)))
  refine hs.thin z ?_ (add_le_add le_rfl he)
  intro C _ _ d hd
  refine (HAPI.mono _ (fun x => u x.1.2 + d x.2) ?_).trans ?_
  · intro x y eq
    unfold v
    linear_combination eq
  · refine (HAPI.card _ t (fun _ => ht (Set.add_mem_add (hD _) (hd _)))
      (K := z + log (Fintype.card P)) ?_).trans ?_
    · rwa [exp_add,exp_log (by exact_mod_cast Fintype.card_pos)]
    · linarith only [hl,k.R.cost_nn 42]

end Kit
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Shadow

/-!
# Energy bids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    [TensorMeasured D] {W : Backstage C M} {f : TFun C D}
    {N J L S : Type} [Fintype N] [Fintype J] [Finite S]

section
variable (X : Block W f N) (B : Book M J L) (q : Params)
    (F : Score (Sb X.out)) (c : Cell f)

def test := plan ((X.feed c).base B q) (c.send F)

def bid := best ((X.feed c).base B q) (c.send F)

end

/-- Width tested at optimal energy. -/
def shade (B : Book M J L) (q : Params)
    (X : S → Block W f N)
    (F : Score (Sb (bipro fun s => (X s).out)))
    (c : Cell f) (w : S → ℝ) : ℝ :=
  (c.shadow (X := fun s => (X s).out) ((sum X).test B q F c)).width w

variable {B : Book M J L} {q : Params} [TensorExact C]

section
variable {X : Block W f N} {F : Score (Sb X.out)}

lemma Works.test (h : X.Works B q) (hf : F.Bounded) (c : Cell f) :
    (X.test B q F c).L2 :=
  ((h.pad c.stage).rest.priceReg.bounded_plan (hf.mapScore _)).l2

lemma Works.gross_le_bid (h : X.Works B q) (hf : F.Bounded) (c : Cell f) :
    gross (X.base B q) F ≤ X.bid B q F c := by
  have u := (h.rest.raw_pre c.stage).earn_le c.pos hf.l2.l1 F
  rw [earn,Score.nd2_self,zero_pow (by decide),zero_div,sub_zero] at u
  exact u.trans ((h.rest.pad c.stage).priceReg.earn_le (hf.mapScore _) (hf.l2.mapScore _))

omit [Fintype J] in
lemma Steady.bid_le {V μ} (h : X.Steady (B.resting q) q.R μ V)
    (hf : F.Bounded) (c : Cell f) :
    X.bid B q F c + (X.test B q F c).nd2 (c.send F) ^ 2/2 ≤
      (√V+|μ|)*(X.test B q F c).nd2 0 := by
  have v : (X.test B q F c).L2 :=
    ((h.pad c.stage).priceReg.bounded_plan (hf.mapScore _)).l2
  rw [bid,best,earn, ← test,sub_add_cancel]
  exact ((h.pad c.stage).gross_le v.l1).trans
    ((h.padded c.stage).gross_bound (h.pad c.stage).regular v)

end

theorem bounds {I K : Type} [Fintype I] [Fintype K]
    {t : Stats L} (ht : t.Good q)
    (l : I × K → L)
    {X : S → Block W f N}
    (h : (sum X).Works B q)
    (v : (sum X).Steady (B.resting q) q.R (t.σ l) (t.V l))
    {Λ : FinLaw S} (hΛ : ⇑Λ = bipro.share (fun s => (X s).out))
    (w : I → S → ℝ) (u : S → ℝ)
    (hu : ∀ s, √q.R * u s = ∑ i, w i s)
    (small : Score.chargeRms (fun s => (X s).out) u ≤ q.H)
    {F G : Score (Sb (bipro fun s => (X s).out))}
    (hf : F.InRange (-√q.R) (√q.R))
    (hg : G.L2)
    {n : ℕ} (dist : G.nd2 F ≤ 2 * √n)
    (c : Cell f) :
    ∃ d, (sum X).bid B q F c + d ^ 2/2 ≤
      (√(t.V l) + |t.σ l|) * (√q.R + d) ∧
      q.H ^ 6 * √q.R * (G.width u - 2 * q.H * (2 * √n + d)) ≤
        (∑ i, t.A (fun k => l (i,k)) * shade B q X F c (w i)) +
        2 * t.mismatch q Λ w l * (√q.R + d) := by

  let T : Score (Sb (c.stage.out ⊗ₒ bipro fun s => (X s).out)) := (sum X).test B q F c
  let d := T.nd2 (c.send F)
  have tv : T.L2 := h.test hf.bounded c
  have r : (c.send F).InRange (-√q.R) (√q.R) := hf.mapScore _
  have norm : T.nd2 0 ≤ √q.R + d :=
    (Score.nd2_triangle tv r.l2 Score.bounded_zero.l2).trans
      (by rw [add_comm _ d]; exact add_le_add le_rfl (r.nd2_zero_le (Real.sqrt_nonneg _)))
  have near : T.nd2 (c.send G) ≤ 2 * √n + d := by
    apply (Score.nd2_triangle tv r.l2 (hg.mapScore _)).trans
    rw [add_comm _ d]
    refine add_le_add le_rfl ?_
    erw [(pre _ _).nd2_mapScore c.pos F G, F.nd2_comm]
    exact dist
  exact ⟨d, (v.bid_le hf.bounded c).trans (mul_le_mul_of_nonneg_left norm (by positivity)),
    c.cost h.valid ht l hΛ w u hu small hg tv near norm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

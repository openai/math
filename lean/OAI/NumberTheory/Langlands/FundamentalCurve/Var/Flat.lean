module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Network
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Take

/-!
Exact rank condition for networks
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Matrix MatrixVolume
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]

private lemma flat {n : ℕ} {A : StarSubalgebra ℝ (Mat n)} {a : ℝ} {V : Volume n}
    (v : Laws A a V) {ι : Type} [Fintype ι] :
    V.v (base a ι) = 1 := by
  classical
  have h (κ : Type) : Herm A (base a κ) := by
    rw [show base a κ = (1/a) • (1 : Sq n κ) by
      ext i j : 1
      by_cases e : i = j <;> simp [e,base,diagVal]]
    exact Herm.one.smul _
  induction k : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp k
    exact v.empty _
  | succ m ih =>
    let e : (Fin m ⊕ Unit) ≃ ι := Fintype.equivOfCardEq (by simp [k])
    rw [← v.perm e (h _), show (base a ι).submatrix e e = augment a (base a (Fin m)) 0 1 by
      ext i j : 1
      cases i <;> cases j <;>
        simp [augment, MatrixVolume.attach, base, diagonal_apply],
      v.split (h _) zero_le_one, ih (Fintype.card_fin _), mul_one]

variable {D : Arc M N} {V : Voice D} {n : Machine D.P}

lemma Arc.flat_rate {ι : Type} [Fintype ι] (p : ι → Bool) :
    D.L.rate p (M.eye _) = 1 := by
  classical
  rw [Meter.rate,M.eye_eq,M.strip_one, Volume.mix]
  have e (n : ℕ) : leaves M.a (counts p n) (1 : Sq M.n _) = base M.a _ := by
    ext i j : 1
    simp [leaves]
  simp_rw [e, flat D.meter.laws]
  exact tendsto_const_nhds.limUnder_eq

lemma Network.by_sheet {c : Loom D.P n.A} {l} {d : c.pos → Desk V n} (hn : D.Green n)
    (hl : 1 ≤ l)
    (posted : ∀ i, (d i).Posting (c.lab i) l)
    (sep : Separate c)
    (sheet : D.L.sheetOver c (D.L.cov n) = M.eye _) :
    Network c l d := by
  refine ⟨hl,posted,sep,fun c' e => ?_⟩
  have sheet' : D.L.sheetOver c' (D.L.cov n) = M.eye _ := by
    rw [show D.L.sheetOver c' _ = (D.L.sheetOver c _).submatrix e e from
          (D.L.back_emb _ e).symm,
        sheet, M.eye_submatrix e.injective]
  have bonus : D.L.bonuses c' = 1 := by
    refine Finset.prod_eq_one (fun i _ => D.meter.individual ?_)
    obtain ⟨_,_,p,he,_⟩ := posted (e i)
    rw [← e.lab i, ← he]
    exact p.individual
  rw [Scene.rk_link,D.jewel.fare c' hn,Meter.fare,sheet',Arc.flat_rate, bonus,
    mul_one,mul_one]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

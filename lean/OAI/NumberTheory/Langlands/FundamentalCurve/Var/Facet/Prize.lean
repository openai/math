module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Take

/-!
# Exact prices on a green core
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

open Matrix
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable [Tensor N] [Abel N] [Measured N]
variable {L : Meter M P} {S : Scene P} (l : L.Sound S)
variable {A : Shape} {m : Machine P}

include l

lemma pd_sheet (h : L.Green m) : M.PD (L.sheet m) := by
  rw [l.sheet_base h.spread]
  exact h.pd.pd

lemma over_spread {c : Loom P A} (hc : L.AllSpread c) (X) :
    L.sheetOver c X = M.resp X (L.queries c) := by
  rw [Meter.sheetOver, l.diag_spread hc]
  rfl

variable [MatrixVolume.MixedTheorem]

lemma positive (h : L.Green m) : 0 < S.total m :=
  l.rk_core_pos h.spread h.pd

lemma total (h : L.Green m) :
    S.total m = L.bonuses m.pins * M.det (L.sheet m) := by
  rw [l.sheet_base h.spread]
  exact l.rk_core h.spread h.pd

lemma fare (c) (h : L.Green m) :
    S.total (m.take c) = S.total m * L.fare c (L.cov m) := by
  rw [Meter.fare, ← mul_assoc]
  exact l.rk_take h.spread h.pd c

lemma fare_spread {c : Loom P A} (hc : L.AllSpread c) {X}
    (hx : M.PD (M.resp X (L.queries c))) :
    L.fare c X = L.bonuses c * M.det (M.resp X (L.queries c)) := by
  rw [Meter.fare, over_spread l hc]
  exact congrArg _ (M.pollen_det l.laws hx hc)

private lemma remove (h : L.Green m) {ι κ : Type} [Fintype ι] [Fintype κ]
    {p : ι → Bool} {D : M.Sq ι} (hd : D.IsHermitian)
    (u : κ → ι) (v : m.rows → ι) (Q : M.Rect m.A.pos κ) (t : κ → Bool)
    (hb : Function.Bijective (Sum.elim u v))
    (hp : p ∘ v = L.flags m) (ht : p ∘ u = t)
    (hv : D.submatrix v v = L.sheet m)
    (hc : D.submatrix u v = fromCols Qᴴ 0) :
    L.rate p D = M.det (L.sheet m) *
      L.rate t (D.submatrix u u - Qᴴ * L.cov m * Q) := by
  classical
  have hc' : D.submatrix u v =
      Qᴴ * (M.entry (@Sum.inl _ m.pins.pos))ᴴ := by
    rw [hc, M.entry_inl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      mul_fromCols, conjTranspose_one, conjTranspose_zero, Matrix.mul_one, Matrix.mul_zero]
  have hi : L.cov m = (M.inv (L.sheet m)).submatrix Sum.inl Sum.inl := by
    rw [l.sheet_base h.spread, h.pd.inv_left]
    rfl
  change M.pollen L.V _ _ = _ * M.pollen L.V _ _
  rw [M.pollen_remove l.laws u v hd hb
      (fun i => (congrFun hp i).trans (Meter.flags_all h.spread i))
      (hv.symm ▸ pd_sheet l h), ht,
    ModeAlg.cull, hc', hv, ModeAlg.schur, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, hi,
    M.submatrix_eq_mul (M.inv _)]
  simp only [Matrix.mul_assoc]

variable [TensorMeasured N] {B : Badge P}

lemma gems (w : Shape) (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos)
    (hb : B.Sound S L) (h : L.Green m) (hσ : Function.Involutive σ) :
    rk (B.overlay S m w f σ) =
      S.total m * B.scale ^ Fintype.card w.pos *
        L.rate (fun _ => false) (Meter.gems B f σ (L.cov m)) := by
  rw [hb.rank m w f σ hσ, total l h]
  change _ * L.rate _ _ = _
  rw [remove l h (L.hermitian_badgeSheet _ f hσ _) Sum.inr Sum.inl (M.active f)
    (fun _ => false) (Equiv.sumComm ..).bijective rfl rfl rfl ?_,
    ← mul_assoc, mul_right_comm _ _ (M.det _)]
  · rfl
  · change (fromRows _ _)ᴴ = _
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero]

lemma prize (c : Loom P m.A) (w : Shape) (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos)
    (hb : B.Sound S L) (h : L.Green m) (hσ : Function.Involutive σ) :
    rk (B.overlay S (m.take c) w f σ) = S.total m * L.prize B c f σ (L.cov m) := by
  let ι := M.Layers w.pos
  let D := L.badgeSheet (m.take c) f σ B.extra
  let u : ι ⊕ c.pos → (m.take c).rows ⊕ ι := Sum.elim Sum.inr (Sum.inl ∘ m.surplus c)
  let v : m.rows → (m.take c).rows ⊕ ι := Sum.inl ∘ m.kept c
  have hu : D.submatrix u u = M.attach (M.wired σ B.extra) 0 (L.diag c) := by
    rw [← L.sheet_surplus m c]
    ext (i|i) (j|j) : 1
    · rfl
    · exact star_zero _
    · exact (star_zero _).symm
    · rfl
  have hc : D.submatrix u v = fromCols (fromCols (M.active f) (L.queries c))ᴴ 0 := by
    ext (i|i) (j|j) : 1
    · rfl
    · exact star_zero _
    · exact congrFun (congrFun (L.sheet_cross m c) i) (.inl j)
    · exact congrFun (congrFun (L.sheet_cross m c) i) (.inr j)
  have huv : Function.Bijective (Sum.elim u v) := by
    let e := (Equiv.sumAssoc ι c.pos m.rows).trans <|
      (Equiv.sumComm ..).trans (Equiv.sumCongr (Equiv.ofBijective _ (m.bijective_take c))
        (Equiv.refl _))
    rw [show Sum.elim u v = e from funext (by rintro ((_|_)|_) <;> rfl)]
    exact e.bijective
  have hx : (L.cov m).IsHermitian := h.pd.cov.hermitian
  rw [hb.rank (m.take c) w f σ hσ, L.bonuses_take, total l h, Meter.prize,
    L.gems_attach _ _ _ _ hx, M.sandwich_apply, conjTranspose_conjTranspose]
  change _ * L.rate _ D = _
  rw [remove l h (D := D) (p := Sum.elim (L.flags (m.take c)) (fun _ => false))
     (L.hermitian_badgeSheet (m.take c) f hσ _) u v _
    (Sum.elim (fun _ => false) (L.tags c)) huv (L.flags_kept m c)
    (by funext i; cases i <;> rfl) (L.sheet_kept m c) hc, hu]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

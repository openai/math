module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet.Scan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet.Prize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Tile

/-!
# Synchronized defect and volume estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

open MatrixVolume MatrixVolume.Process Filter
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable {L : Meter M P}
variable {m z : Machine P}
variable {ι : Type} [Fintype ι] {k : ℕ}

abbrev rows (s : m.Iso z) : m.rows ≃ z.rows := Equiv.sumCongr s.a s.p.equiv

def Ready (L : Meter M P) (T : M.Sq ι) (b : ι → Bool)
    (q : Fin k ↪ ι) (r : M.Sq Unit) (η : ℝ) (B : ℕ) : Prop :=
  M.PD r ∧ ∀ G : Corps M.A (M.strip T) b B,
    |L.V.mix M.a G.p G.D / factor M.a G.core - factor M.a (M.strip T)| ≤ η ∧
      G.Pays L.V M.a q (M.strip r) η

variable [Tensor N] [Abel N] [Measured N] {S : Scene P}
  [MixedTheorem] (l : L.Sound S)
variable {T : M.Sq ι} {r : M.Sq Unit} {η : ℝ}

include l

lemma ready (h : M.PD T) (b : ι → Bool) (q : Fin k ↪ ι) (hr : M.PD r)
    (hti : (M.inv T).submatrix q q = M.tile _ (M.inv r))
    (hη : 0 < η) :
    ∀ᶠ B in atTop, Ready L T b q r η B := by
  filter_upwards [process l.laws (MixedTheorem.result l.laws) b
    ((M.herm_strip _).mpr h.hermitian) ((M.pos_strip _).mpr h) q
    ((M.pos_strip _).mpr hr) (h.pivot_cut q hr hti) hη] with B he
  exact ⟨hr,he⟩

lemma run {B} {b : ι → Bool} {q : Fin k ↪ ι}
    (h : Ready L T b q r η B)
    (hm : L.Green m) (c : Loom P m.A)
    (e : Slots b B ≃ c.pos)
    (htag : ∀ i, L.tags c (e i) = !(b i.1))
    (htar : (M.strip (L.sheetOver c (L.cov m))).submatrix e e =
      buds (counts b B) (M.strip T))
    {d : Loom P z.A} (s : (m.take c).Iso (z.take d)) (hs : L.static (z.take d))
    (σ : Bool) (hq : ∀ i, b (q i) = σ)
    (f : PaidSlots k σ B ≃ d.pos)
    (hf : ∀ i j j', j.val = j'.val →
      rows s (m.surplus c (e ⟨q i,j⟩)) = z.surplus d (f (i,j')))
    (w : d.pos → Portion M)
    (hw : ∀ i j, w (f (i,j)) = payment σ r B j.val)
    (hi : ∀ i, L.InRange (d.lab i).stamp (w i)) :
    |S.total (z.take d) - S.total m * L.bonuses c * M.det T| ≤
      η * S.total m * L.bonuses c ∧
    L.defect S z d w ≤ η * S.total m * L.bonuses c := by
  let D := L.sheet (z.take d)
  let p := L.flags (z.take d)
  let u := rows s ∘ m.surplus c ∘ e
  let v := rows s ∘ m.kept c
  have hd : D.submatrix (rows s) (rows s) = L.sheet (m.take c) :=
    L.sheet_hop s.emb
  have hp : p ∘ rows s = L.flags (m.take c) :=
    L.flags_hop s.emb
  have hv : D.submatrix v v = L.sheet m := by
    change (D.submatrix (rows s) (rows s)).submatrix (m.kept c) (m.kept c) = _
    rw [hd,L.sheet_kept]
  have hu (i) : p (u i) = !(b i.1) :=
    (congrFun hp _).trans (htag i)
  let G : Corps M.A (M.strip T) b B := {
    R := (z.take d).rows, C := m.rows
    D := M.strip D, p := p, u := u, v := v
    bij := by
      let g := (Equiv.sumCongr e (Equiv.refl m.rows)).trans <|
        (Equiv.ofBijective _ (m.bijective_take c)).trans (rows s)
      rw [show Sum.elim u v = g from funext (by rintro (_|_) <;> rfl)]
      exact g.bijective
    pu := hu
    pv i := (congrFun hp _).trans ((congrFun (L.flags_kept m c) i).trans (Meter.flags_all hm.spread i))
    herm := (M.herm_strip _).mpr (L.hermitian_sheet _)
    pos := by rw [← M.strip_submatrix, hv]; exact (M.pos_strip _).mpr (pd_sheet l hm)
    target := by
      rw [← M.strip_cull]
      change (M.strip (M.cull (D.submatrix (rows s) (rows s))
        (m.surplus c) (m.kept c))).submatrix e e = _
      rw [hd,l.cull_core hm.spread hm.pd]
      exact htar
  }
  obtain ⟨ha,hpay⟩ := h.2 G
  have hc : factor M.a G.core = M.det (L.sheet m) := by
    change factor M.a (M.strip (D.submatrix v v)) = _
    rw [hv,M.factor_strip]
  have hwgt : S.total m * L.bonuses c = L.bonuses (z.take d).pins * factor M.a G.core := by
    rw [L.bonuses_hop s, L.bonuses_take, hc, total l hm, mul_right_comm]
  rw [mul_assoc η, hwgt]
  constructor
  · conv_lhs => rw [Scene.total, l.rank]
    have hpos := G.pos.factor_pos M.a
    rw [M.factor_strip, div_sub' hpos.ne', abs_div, abs_of_pos hpos,
      div_le_iff₀ hpos] at ha
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (l.bonuses_pos _), mul_left_comm η]
    exact mul_le_mul_of_nonneg_left ha (l.bonuses_pos _).le
  · rw [mul_left_comm η]
    apply l.kernel hs hi (payment_pos h.1 f hw)
    let cast (i) := finCongr (show counts b B (q i) = if σ then B else 1 by simp [counts,hq])
    have hf' (i j) : G.u ⟨q i,j⟩ = z.surplus d (f (i,cast i j)) := hf _ _ _ rfl
    have hs' (t) : L.spread (d.lab t).stamp = !σ := by
      obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective t
      obtain ⟨j,rfl⟩ := (cast i).surjective j
      change p (z.surplus d (f _)) = _
      exact (congrArg p (hf' i j).symm).trans
        ((hu _).trans (congrArg Bool.not (hq i)))
    filter_upwards [hpay] with n hn
    apply invoice L f hs' hw
    intro _ g hg
    apply hn g
    intro i x
    refine Iff.trans ?_ (hg i x)
    exact (cast i).exists_congr (fun j => eq_iff_eq_cancel_left.mpr (hf' i j))

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

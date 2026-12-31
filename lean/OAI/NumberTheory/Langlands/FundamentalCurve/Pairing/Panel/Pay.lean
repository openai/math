module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Receipt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Symbol

/-! # From cheap theta lifts to bills -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k}

namespace Panel

variable [Points k]

/-- A point with a cheap lift (actually a lift charging its positive side is enough). -/
def Tender (F : Panel K b B) (d : Deco B) (x : Phi B) (t : ℝ) : Prop :=
  ∃ D, Phi.Lift x D ∧ F.Charge d (Trop.map d.mer.hom D) t

variable {F : Panel K b B} {d : Deco B}

namespace Packed

/-- Uniform constants absorbed by the budget. -/
def budget (c : Cost B) (C : ℝ) : Budget B where
  cost := ⟨c.entries, c.bound * (2 * |C|), mul_nonneg c.nonneg (by positivity)⟩
  atoms := {⟨1,BillAtom.theta k⟩}
  finite := Set.finite_singleton _
  bound := ‖(1 : LCQ B)‖
  nonneg := norm_nonneg _
  length := 1

lemma pay_lift (hu : ¬ d.unitBills) {c : Cost B} {C : ℝ} (hC : 0 ≤ C)
    {x D} (hx : Phi.Lift x D) {s : ℝ} (hs : 0 ≤ s)
    (hc : c.Covers d.mer (Trop.map d.mer.hom D) (C*s^2)) :
    (budget c C).Pays (𝟙 _) d x s := by
  obtain ⟨e,he,h⟩ := hx
  refine ⟨hs,.of ⟨_,_,1,e,e • x,Set.mem_singleton _,le_rfl,he,⟨?_,(hu · |>.elim)⟩,?_⟩⟩
  · have hz := h.post d.mer
    rw [Category.id_comp, map_smul] at hz
    obtain ⟨u,hU,h⟩ := hz
    refine ⟨u,hU,⟨sq_nonneg _,?_⟩⟩
    change Charges c.entries d.mer hU.term (c.bound * (2 * |C|) * _)
    have eq : c.bound * (2 * |C|) * (e * s)^2 =
        ((2 * (e:ℚ)^2 : ℚ) : ℝ) * (c.bound * (C*s^2)) := by
      rw [abs_of_nonneg hC]
      push_cast
      ring
    rw [eq,h]
    exact hc.2.smul (by positivity)
  · rw [one_smul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

variable (P : F.Packed d)
include P

lemma pb_range (x : Phi B) : x ∈ LinearMap.range (Phi.map d.inc) := by
  let i : B ⟶ d.Pb := CommAlgCat.ofHom ((AlgHom.id k B).codRestrict d.pb P.pb)
  have : i ≫ d.inc = 𝟙 _ := rfl
  exact ⟨Phi.map i x, by rw [← Phi.map_comp, this, Phi.map_id]⟩

lemma constant {x t} (h : F.Tender d x t) : IsSymbol d (fun _ => x) := by
  obtain ⟨D,hx,h⟩ := h
  obtain ⟨c,hc,h'⟩ := P.cover_single h
  exact IsSymbol.constant (P.pb_range x) (b := budget c t) hc
    (pay_lift P.noUnit (charge_nonneg h) hx zero_le_one (by simpa))

/-- A simultaneous bill from catalog pricing, after movement. -/
theorem pay {ι : Type*} [Countable ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → Phi B} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : ∀ i, F.Tender d (x i) (C * (s i)^2)) :
    ∀ᶠ r in F.folds d, ∃ b : Budget B, b.Valid d ∧
      ∀ i, b.Pays (𝟙 _) d (Phi.map r.pull (x i)) (s i) := by
  choose D hx h using h
  filter_upwards [P.cover h] with r hr
  obtain ⟨c,hc,h⟩ := hr
  refine ⟨budget c C,hc,fun i => pay_lift P.noUnit hC ((hx i).map r.pull) (hs i) ?_⟩
  specialize h i
  rw [← Trop.map_comp] at h ⊢
  change c.Covers d.mer (Trop.map (r.pull ≫ d.mer).hom _) _
  rw [← r.hom.mer_merMap]
  exact h

end Packed
end Panel
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

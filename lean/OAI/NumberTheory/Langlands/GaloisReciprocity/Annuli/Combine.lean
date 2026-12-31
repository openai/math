module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Larger

/-!
# Combining offers for finitely many frames

Prove Guarantees from a one-frame hypothesis. Filters implicit:
there exists an auxiliary extension after which all sufficiently
small extensions (in the sense of LExt.Small) work at final precision.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

open scoped Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

def ValidAt (allowed : Venue p → Prop) (f : Frame p d L)
    (k : ℕ) (sharp : Bool) (c B : ℕ) (S : Finset (QpBar p)) (ε η : ℝ)
    (M : ℕ) (K₀ : LExt p) (H : ℕ) (C Tmax δ : ℝ) : Prop :=
  ∀ K ≥ K₀, K.Small H c δ →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), f.Offers allowed k sharp c B M S ε η C Tmax K h

def Guaranteed (allowed : Venue p → Prop) (f : Frame p d L)
    (k : ℕ) (sharp : Bool) (c : ℕ) : Prop :=
  ∀ B, 0 < B → ∃ S, ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∀ᶠ M in atTop, ∃ K₀, ∀ᶠ H in atTop, ∃ C,
      ∀ Tmax, 0 < Tmax → ∃ δ, 0 < δ ∧
        ValidAt allowed f k sharp c B S ε η M K₀ H C Tmax δ

variable {allowed : Venue p → Prop} {f : Frame p d L}
  {k c B M : ℕ} {sharp : Bool} {S S' : Finset (QpBar p)} {ε η C C' T : ℝ}

lemma Frame.Offers.mono {K : LExt p} {h}
    (v : f.Offers allowed k sharp c B M S ε η C T K h)
    (hs : S ≤ S') (hC : C ≤ C') :
    f.Offers allowed k sharp c B M S' ε η C' T K h := by
  intro u hu V hV I _ g hg π hπ z hz σ hσ T₀ hT₀
  obtain ⟨t, w⟩ := v u hu V hV g hg π hπ z hz σ hσ T₀ hT₀
  exact ⟨t, {
    w with
    pp_le := w.pp_le.trans hC
    yy_le := w.yy_le.trans hC
    price_le := w.price_le.trans hC
    bundle := fun i j e ↦ w.bundle i j fun a ha ↦ e a (hs ha)
    }⟩

lemma Guaranteed.eventually (v : Guaranteed allowed f k sharp c) (hB : 0 < B) :
    ∀ᶠ S in atTop, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∀ᶠ M in atTop, ∀ᶠ K₀ in atTop, ∀ᶠ H in atTop, ∀ᶠ C in atTop,
        ∀ T, 0 < T → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ValidAt allowed f k sharp c B S ε η M K₀ H C T δ := by
  obtain ⟨S, w⟩ := v B hB
  filter_upwards [eventually_ge_atTop S] with S' hs
  intro ε η e n
  filter_upwards [w ε η e n] with M hM
  obtain ⟨K₀, g⟩ := hM
  filter_upwards [eventually_ge_atTop K₀] with K₁ hk
  filter_upwards [g] with H hH
  obtain ⟨C, m⟩ := hH
  filter_upwards [eventually_ge_atTop C] with C' hC
  intro T hT
  obtain ⟨δ, hδ, r⟩ := m T hT
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)] with δ' hd
  intro K hK hsK
  filter_upwards [r K (hk.trans hK)
    ⟨hsK.top, hsK.tiny.trans hd, hsK.tax.trans hd⟩] with h a
  exact a.mono hs hC

/-- Canonical price predicate for a family of allowed venues. -/
abbrev pricePredicate
    (ok : ∀ (p : ℕ) [Fact p.Prime], Venue p → Prop) : Pricer where
  Promise := Guaranteed (ok _)

theorem combine [LExt.Theory p]
    (ok : ∀ (p : ℕ) [Fact p.Prime], Venue p → Prop) :
    letI := pricePredicate ok
    Guarantees p (ok p) := by
  intro α _ d L _ _ _ k sharp c hc F hF B hB
  classical
  have h' : ∀ f ∈ F, Guaranteed (ok p) f k sharp c := hF
  obtain ⟨S, g⟩ := ((eventually_all_finite F.finite_toSet).mpr
    (fun f hf ↦ (h' f hf).eventually hB)).exists
  refine ⟨S, fun ε η e n ↦ ?_⟩
  filter_upwards [(eventually_all_finite F.finite_toSet).mpr
    (fun f hf ↦ g f hf ε η e n)] with M m
  intro K
  obtain ⟨K₀, hK, a⟩ := ((eventually_ge_atTop K).and
    ((eventually_all_finite F.finite_toSet).mpr m)).exists
  obtain ⟨H, w, b⟩ := ((K₀.eventually_small c hc).and
    ((eventually_all_finite F.finite_toSet).mpr a)).exists
  obtain ⟨C, hC, s⟩ := ((eventually_gt_atTop (H : ℝ)).and
    ((eventually_all_finite F.finite_toSet).mpr b)).exists
  have hH := Nat.cast_nonneg (α := ℝ) H
  refine ⟨C, hH.trans_lt hC, fun T δ hT hδ ↦ ?_⟩
  have ie : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ≤ δ := Ioc_mem_nhdsGT hδ
  obtain ⟨d', ⟨hd, hd'⟩, t⟩ := (ie.and
    ((eventually_all_finite F.finite_toSet).mpr (fun f hf ↦ s f hf T hT))).exists
  obtain ⟨L', hL, l⟩ := w d' hd
  exact ⟨L', hK.trans hL, (L'.diff_le hH l.top).trans hC.le, l.tax.trans hd',
    fun i ↦ (L'.contact_le hH l.top i).trans (l.tiny.trans hd'),
    (eventually_all_finite F.finite_toSet).mpr fun f hf ↦ t f hf L' hL l⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

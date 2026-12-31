module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Coupon
public import OAI.NumberTheory.Langlands.Plaques.WeightFixed
import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice

/-!
# Spanning by tokens

The box office's criterion can be checked in the ambient space of
bounded functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall

variable {R : Roster} {D : Setting R}

lemma spanned_iff_token (w : D.plaques.weights) :
    Spanned w ↔ w.val ∈ Submodule.span ℂ (Set.range (fun t : Token D => t.weight.val)) := by
  constructor
  · rintro ⟨I, _, t, c, rfl⟩
    rw [Submodule.coe_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (t i)))
  · intro h
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    refine ⟨f.support, inferInstance, Subtype.val, fun i => f i.val, ?_⟩
    apply Subtype.ext
    rw [Submodule.coe_sum, ← hf]
    exact (f.support.sum_attach (fun i => f i • i.weight.val)).symm

lemma Token.fixed (t : Token D) : Plaques.Fixed R.JBox (D.plaques.diagram ⁻¹' t.U) := by
  intro j hj
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, D.plaques.diagram_smul]
  exact Set.ext_iff.mp (t.coin.fixed j hj) _

lemma Token.fixed_weight (t : Token D) : t.weight.val ∈ Plaques.fixedFun R.JBox := by
  intro j hj
  change Plaques.act j (Plaques.ind (D.plaques.diagram ⁻¹' t.U)) = _
  rw [Plaques.act_ind, t.fixed j hj]
  rfl

lemma Spanned.fixed {w : D.plaques.weights} (h : Spanned w) :
    w.val ∈ Plaques.fixedFun R.JBox := by
  rw [spanned_iff_token] at h
  exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr Token.fixed_weight)) h

variable {U : Set D.D}

lemma coin_mint (small : U ∈ D.plaques.small) (fixed : Plaques.Fixed R.JBox U) :
    D.Coin (D.plaques.extend U) :=
  Setting.extend_coin (D.plaques.sub small) fixed

/-- Mint a token for a small plaque fixed by the box subgroup. -/
def mint (small : U ∈ D.plaques.small) (fixed : Plaques.Fixed R.JBox U) :
    Token D where
  U := D.plaques.extend U
  coin := coin_mint small fixed
  small := by rwa [D.plaques.diagram_preimage_extend (D.plaques.sub small)]

lemma mint_weight (small : U ∈ D.plaques.small) (fixed : Plaques.Fixed R.JBox U) :
    (mint small fixed).weight = D.plaques.chip small := by
  apply Subtype.ext
  change Plaques.ind (D.plaques.diagram ⁻¹' D.plaques.extend U) = Plaques.ind U
  rw [D.plaques.diagram_preimage_extend (D.plaques.sub small)]


/-- Spanning by fixed small plaque indicators, in the ambient space. -/
lemma spanned_iff (w : D.plaques.weights) :
    Spanned w ↔ w.val ∈ Submodule.span ℂ (Plaques.ind '' {s | s ∈ D.plaques.small ∧ Plaques.Fixed R.JBox s}) := by
  have e : Set.range (fun t : Token D => t.weight.val) =
      Plaques.ind '' {s | s ∈ D.plaques.small ∧ Plaques.Fixed R.JBox s} := by
    ext
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t.small, t.fixed⟩, rfl⟩
    · rintro ⟨s, ⟨hs, fs⟩, rfl⟩
      exact ⟨mint hs fs, congrArg Subtype.val (mint_weight hs fs)⟩
  rw [spanned_iff_token, e]

lemma closure_spanned [R.Valid] :
    closure {w : D.plaques.weights | Spanned w} = D.plaques.weightsFixed R.JBox := by
  let W := Submodule.span ℂ
    {w | ∃ (s : Set D.D) (h : s ∈ D.plaques.small), Plaques.Fixed R.JBox s ∧ w = D.plaques.chip h}
  refine le_antisymm (closure_minimal (fun _ h => Spanned.fixed h) (D.plaques.weightsFixed_closed _)) ?_
  rw [D.plaques.weightsFixed_eq _ R.JBox_co.isCompact]
  change closure (W : Set D.plaques.weights) ⊆ _
  apply closure_mono
  suffices W ≤ (Submodule.span ℂ
      (Plaques.ind '' {s | s ∈ D.plaques.small ∧ Plaques.Fixed R.JBox s})).comap
        D.plaques.weights.subtype from
    fun w hw => (spanned_iff w).mpr (this hw)
  apply Submodule.span_le.mpr
  rintro _ ⟨_, hs, fs, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨hs, fs⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice

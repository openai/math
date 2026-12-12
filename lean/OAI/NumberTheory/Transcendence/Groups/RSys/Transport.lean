module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Match
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup

/-!
# Transport properties

If `Transport` holds, rational vectors and subspaces stable for X are taken
to well defined rational vectors and subspaces stable for Y.

Theorem `Matches.transport`: if the transport property holds on a base
class (with the groups of the systems as M, N), then it holds on all
pairs matched from that base class.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix Function

variable {K L : IntermediateField ℚ ℂ} {I J E : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {σ : GalC}
variable {X : RSys K I n} {Y : RSys L J n} {c : E → GL n ℂ}
  {X' : RSys K I m} {Y' : RSys L J m} {c' : E → GL m ℂ}
variable {M N : Subgroup (GL n ℂ)}

namespace Transport

lemma mem_iff (h : Transport σ X Y c M N) {a b : GL n ℂ}
    (he : X.bridge Y σ * a = b * X.bridge Y σ) :
    b ∈ N ↔ a ∈ M := by
  simpa only [he, mul_inv_cancel_right] using h.conj a

lemma inv_conj (h : Transport σ X Y c M N) (b : GL n ℂ) :
    (X.bridge Y σ)⁻¹ * b * X.bridge Y σ ∈ M ↔ b ∈ N :=
  (h.mem_iff (by simp [mul_assoc])).symm

lemma vector (h : Transport σ X Y c M N)
    {v : n → ℂ} (hr : IsRationalPoint ℚ v) (hs : ∀ a ∈ M, a.val *ᵥ v = v) :
    let w := (X.bridge Y σ).val *ᵥ v
    IsRationalPoint ℚ w ∧ (∀ b ∈ N, b.val *ᵥ w = w) ∧
      twist σ (X.P.val *ᵥ v) = Y.P.val *ᵥ w ∧
      ∀ e, (c e).val *ᵥ v = w := by
  intro w
  have hx (d : GL n ℂ) (hd : (X.bridge Y σ)⁻¹ * d ∈ M) : d.val *ᵥ v = w := by
    refine minj_gl (X.bridge Y σ)⁻¹ ?_
    unfold w
    rw [gl_inv_mulVec_cancel, mulVec_mulVec]
    exact hs _ hd
  refine ⟨fun τ hτ => ?_, fun b hb => ?_, ?_, fun e => hx _ (h.coset e)⟩
  · unfold w
    rw [twist_matrix_mulVec, hr τ hτ]
    exact hx _ (h.twists τ)
  · unfold w
    rw [mulVec_mulVec]
    exact hx (b * X.bridge Y σ) (by rw [← mul_assoc, h.inv_conj]; exact hb)
  · unfold w
    rw [twist_matrix_mulVec, hr σ (.rat σ), mulVec_mulVec, ← Units.val_mul, P_mul_bridge]
    rfl

lemma subspace (h : Transport σ X Y c M N)
    {U : Submodule ℂ (n → ℂ)} (hr : DefinedOver ℚ (SetLike.coe U))
    (hs : ∀ a ∈ M, MatStable a.val U) :
    let V := glSub (X.bridge Y σ) U
    DefinedOver ℚ (SetLike.coe V) ∧ (∀ b ∈ N, MatStable b.val V) ∧
      twistSub σ (X.dRSub U) = Y.dRSub V ∧
      ∀ e, glSub (c e) U = V := by
  intro V
  have hx (d : GL n ℂ) (hd : (X.bridge Y σ)⁻¹ * d ∈ M) : glSub d U = V := by
    unfold V
    rw [← (glSub (X.bridge Y σ)).symm_apply_eq, glSub_symm, ← glSub_mul]
    exact (hs _ hd).glSub_eq
  refine ⟨?_, fun b hb => ?_, ?_, fun e => hx _ (h.coset e)⟩
  · refine definedOver_iff_twistSub.mpr fun τ hτ => ?_
    unfold V
    rw [twistSub_glSub, hr.twistSub_eq hτ]
    exact hx _ (h.twists τ)
  · unfold V
    rw [matStable_iff_glSub, ← glSub_mul]
    exact hx _ (by rw [← mul_assoc, h.inv_conj]; exact hb)
  · unfold V
    rw [dRSub_eq_glSub, twistSub_glSub, hr.twistSub_eq (.rat σ),
      dRSub_eq_glSub, ← glSub_mul, P_mul_bridge]

lemma of_mono (ht : Transport σ X' Y' c' X'.group Y'.group)
    {f g} (h : MatchedHom σ X Y c X' Y' c' f g)
    (hi : Injective f.mulVec) :
    Transport σ X Y c X.group Y.group := by
  have he := h.bridge_comm
  have descX {a : GL n ℂ} {a' : GL m ℂ} (ha : a' ∈ X'.group)
      (hc : f * a.val = a'.val * f) : a ∈ X.group :=
    (X.joint_le X' (h.fst.mem_joint_of_mono hi ha hc)).1
  have descY {b : GL n ℂ} {b' : GL m ℂ} (hb : b' ∈ Y'.group)
      (hc : g * b.val = b'.val * g) : b ∈ Y.group :=
    (Y.joint_le Y' (h.snd.mem_joint_of_mono (h.minj_iff.mpr hi) hb hc)).1
  constructor
  · intro a
    constructor
    · intro hb
      obtain ⟨b', hb'⟩ := (Y.mem_group_iff_joint_left Y').mp hb
      have hb'' := (ht.inv_conj b').mpr (Y.joint_le Y' hb').2
      let r := X.bridge Y σ
      rw [show a = r⁻¹ * (r * a * r⁻¹) * r by group]
      exact descX hb'' (msq_mul (msq_mul (msq_inv he) (h.snd.joint_comm hb')) he)
    · intro ha
      obtain ⟨a', ha'⟩ := (X.mem_group_iff_joint_left X').mp ha
      have ha'' := (ht.conj a').mpr (X.joint_le X' ha').2
      exact descY ha'' (msq_mul (msq_mul he (h.fst.joint_comm ha')) (msq_inv he))
  · intro τ
    have hc := congrArg (twist τ) he
    rw [twist_matrix_mul, twist_matrix_mul,
      h.snd.rat τ (.rat τ), h.fst.rat τ (.rat τ)] at hc
    exact descX (ht.twists τ) (msq_mul (msq_inv he) hc)
  · intro e
    exact descX (ht.coset e) (msq_mul (msq_inv he) (h.comm e).symm)

lemma dual (h : Transport σ X Y c X.group Y.group) :
    Transport σ X.dual Y.dual (fun e => glDual (c e)) X.dual.group Y.dual.group := by
  have hmem (G : Subgroup (GL n ℂ)) (a : GL n ℂ) :
      a ∈ G.map glDual ↔ glDual a ∈ G := by
    constructor
    · rintro ⟨_, hg, rfl⟩; rwa [glDual_glDual]
    · exact fun hg => ⟨_, hg, glDual_glDual _⟩
  rw [group_dual, group_dual]
  constructor
  · intro a
    rw [hmem, hmem, dual_bridge, map_mul, map_mul, map_inv, glDual_glDual, h.conj]
  · intro τ
    rw [hmem, dual_bridge, twist_glDual, map_mul, map_inv, glDual_glDual, glDual_glDual]
    exact h.twists τ
  · intro e
    rw [hmem, dual_bridge, map_mul, map_inv, glDual_glDual, glDual_glDual]
    exact h.coset e

lemma of_epi (ht : Transport σ X Y c X.group Y.group)
    {f g} (h : MatchedHom σ X Y c X' Y' c' f g)
    (hs : Surjective f.mulVec) :
    Transport σ X' Y' c' X'.group Y'.group :=
  (ht.dual.of_mono h.dual (minj_transpose.mpr hs)).dual

end Transport

variable {B : MatchPred K I L J E}

lemma Matches.transport (h : Matches σ B X Y c)
    (ht : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      B U V d → Transport σ U V d U.group V.group) :
    Transport σ X Y c X.group Y.group := by
  induction h with
  | of h => exact ht h
  | mono _ hm hi _ ih => exact ih.of_mono hm hi
  | epi _ hm hs _ ih => exact ih.of_epi hm hs

variable {K' L' : IntermediateField ℚ ℂ} {I' J' : Type*}

lemma Transport.congr (h : Transport σ X Y c M N)
    {X₂ : RSys K' I' n} {Y₂ : RSys L' J' n}
    (he : X.bridge Y σ = X₂.bridge Y₂ σ) : Transport σ X₂ Y₂ c M N where
  conj a := by rw [← he]; exact h.conj a
  twists τ := by rw [← he]; exact h.twists τ
  coset e := by rw [← he]; exact h.coset e

lemma Matches.transport_restrict (h : Matches σ B X Y c)
    (hK : K ≤ K') (hL : L ≤ L') (i : I' → I) (j : J' → J)
    (ht : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      B U V d → Transport σ U V d (U.restrict K' i).group (V.restrict L' j).group) :
    Transport σ X Y c (X.restrict K' i).group (Y.restrict L' j).group := by
  suffices Transport σ (X.restrict K' i) (Y.restrict L' j) c
      (X.restrict K' i).group (Y.restrict L' j).group from this.congr rfl
  induction h with
  | of h => exact (ht h).congr rfl
  | mono _ hm hi _ ih => exact ih.of_mono (hm.restrict hK hL i j id) hi
  | epi _ hm hs _ ih => exact ih.of_epi (hm.restrict hK hL i j id) hs

end OAI.NumberTheory.Transcendence.Groups.RSys

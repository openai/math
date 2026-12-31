module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CosetBudget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostBound
public import OAI.NumberTheory.Langlands.ScorePiece

/-!
# Refinement invariance for winding

Transfer bounds between compatible label fields via common refinement.
Used to reduce the proof of WindCost to a field carrying the
representation matrix at the given precision but of controlled
ramification away from the coefficient prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Price

/-- Label coset over an element. -/
def fiber {F K : GField} (h : F ≤ K) (β : F.G) :=
  {γ : K.G | GField.res h γ = β}

variable {F K L : GField}

lemma fiber_preimage (h : F ≤ K) (h' : K ≤ L) (β : F.G) :
    GField.res h' ⁻¹' fiber h β = fiber (h.trans h') β := by
  ext; simp [fiber]

lemma proj_mem_fiber (h : F ≤ K) (β : F.G) (σ : AbsGal ℚ) :
    K.proj σ ∈ fiber h β ↔ F.proj σ = β := by simp [fiber]

lemma coset_fiber (h : F ≤ K) (β : F.G) : Coset F K (fiber h β) :=
  ⟨h,β,rfl⟩

variable {R : Arith} {X : R.Bundle} {b : ℝ}

/-- Slot compatibility across label fields (only on one-band
colored profiles, the sole compatibility needed here). -/
structure Colors (X : R.Bundle) (r w : ℝ)
    (P : (K : GField) → Profile K.G → X.Cut) : Prop where
  slots (K : GField) : IsSlots X r w (P K)
  refine {K L : GField} (h : K ≤ L) {b : ℝ} (I : FBand b) (β : K.G) (a : ℝ) :
    P L (.colored I.lo I.hi (fiber h β) a) = P K (stamp I β a)

variable [R.Coherent]

variable {r w : ℝ}

lemma slot_colored {P : Profile K.G → X.Cut} (hs : IsSlots X r w P)
    (I : FBand b) (C : Set K.G) (a : ℝ) :
    P (.colored I.lo I.hi C a) = ⨆ β ∈ C, P (stamp I β a) := by
  classical
  have he : Profile.colored I.lo I.hi C a =
      C.toFinset.sup (fun β => stamp I β a) := by
    rw [← coat_cap]
    refine le_antisymm ?_ (Finset.sup_le fun β h => ?_)
    · intro z
      rw [coat_apply]
      split
      · rename_i hz
        by_cases h : z.2 ∈ C
        · have ht : stamp I z.2 a ≤ C.toFinset.sup (fun β => stamp I β a) :=
            Finset.le_sup (f := fun β => stamp I β a) (by simpa)
          simpa [stamp_apply,hz,h,cap] using ht z
        · simp only [cap,Set.indicator_of_notMem h,max_self]
          exact Profile.nonneg ..
      · exact Profile.nonneg ..
    · have hβ : β ∈ C := by simpa using h
      simpa [cap,hβ] using stamp_le_coat I (cap C a) β
  rw [he, hs.slot_finset_sup, Finset.sup_eq_iSup]
  simp

namespace Colors

variable {P : (K : GField) → Profile K.G → X.Cut}
    (hs : Colors X r w P) {Y : R.Bundle}

include hs

lemma piece_refine (h : K ≤ L) (I : FBand b) (β : K.G) (f : ℝ → ℝ)
    (M : Score2 Y.Cut) :
    piece X Y (P K) I β f M =
      ⨆ γ ∈ fiber h β, piece X Y (P L) I γ f M := by
  simp only [piece, IndepPair.wound, ← hs.refine h I β, slot_colored (hs.slots L) I (fiber h β),
    IndepPair.iSup_rect]
  rw [iSup_comm]
  exact iSup_congr fun _ => iSup_comm

lemma wind_refine (h : K ≤ L) (I : FBand b) (C : Set K.G)
    (M : K.G → Score2 Y.Cut) (a κ z : ℝ) :
    wind X Y (P K) I C M a κ z =
      wind X Y (P L) I (GField.res h ⁻¹' C) (M ∘ GField.res h) a κ z := by
  simp only [wind]
  conv_lhs => enter [1,β,1,hβ]; rw [hs.piece_refine h]
  apply le_antisymm
  · refine iSup₂_le fun β hβ => iSup₂_le fun γ hγ => ?_
    change GField.res h γ = β at hγ
    subst β
    exact le_iSup₂_of_le γ hβ le_rfl
  · exact iSup₂_le fun γ hγ => le_iSup₂_of_le (GField.res h γ) hγ
      (le_iSup₂_of_le γ (show GField.res h γ = _ from rfl) le_rfl)

lemma wind_transfer
    (hK : F ≤ K) (hL : F ≤ L) (β : F.G)
    {M : K.G → Score2 Y.Cut} {N : L.G → Score2 Y.Cut}
    (he : ∀ σ, F.proj σ = β → M (K.proj σ) = N (L.proj σ))
    (I : FBand b) (a κ z : ℝ) :
    wind X Y (P K) I (fiber hK β) M a κ z =
      wind X Y (P L) I (fiber hL β) N a κ z := by
  let T := K ⊔ L
  have k : K ≤ T := le_sup_left
  have l : L ≤ T := le_sup_right
  rw [hs.wind_refine k, hs.wind_refine l, fiber_preimage, fiber_preimage]
  unfold wind
  refine iSup_congr fun γ => iSup_congr fun hγ => ?_
  obtain ⟨σ,rfl⟩ := T.surjective_proj γ
  rw [proj_mem_fiber] at hγ
  simp only [Function.comp_apply, GField.res_proj, he σ hγ]

lemma cost_transfer
    (hK : F ≤ K) (hL : F ≤ L) (β : F.G)
    {M : K.G → Score2 Y.Cut} {N : L.G → Score2 Y.Cut}
    (he : ∀ σ, F.proj σ = β → M (K.proj σ) = N (L.proj σ))
    {I : FBand b} {a κ q c : ℝ} (ha : 0 ≤ a)
    (h : CostBound X Y (P L) I (fiber hL β) N a κ w r q c) :
    CostBound X Y (P K) I (fiber hK β) M a κ w r q c where
  scalar := by
    have h' := h.scalar
    dsimp only at h' ⊢
    rw [hs.refine, ← coat_cap, (coset_fiber _ _).moment I ha] at h' ⊢
    exact h'
  winding := by
    have h' := h.winding
    rw [hs.refine] at h' ⊢
    simpa only [hs.wind_transfer hK hL β he] using h'

end Colors

section Coeff

open Lab EN

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ZpMatRep p (AbsGal ℚ) ι} {m : ℕ}
    {D E : ALab finiteKit}

/-- Move a reading to a field carrying the representation matrix
at this precision. The fields need not contain each other. -/
lemma IsReading.transfer
    (hK : F ≤ K) (hL : F ≤ L) (β : F.G)
    {r : K.G → Piece D.lab E.lab}
    (hr : IsReading M m K (fiber hK β) D E r)
    (carry : ∀ σ τ, L.proj σ = L.proj τ → M.red m σ = M.red m τ) :
    ∃ s : L.G → Piece D.lab E.lab,
      IsReading M m L (fiber hL β) D E s ∧
        ∀ σ, F.proj σ = β → ∀ x y : D,
          (r (K.proj σ) x = r (K.proj σ) y ↔ s (L.proj σ) x = s (L.proj σ) y) := by
  obtain ⟨u,a,h⟩ := hr
  simp only [proj_mem_fiber] at h
  choose l hl using L.surjective_proj
  let s γ := r (K.proj (l γ))
  have hs σ (e : F.proj σ = β) (x y : D) :
      s (L.proj σ) x = s (L.proj σ) y ↔
        (a + u (M.red m σ⁻¹)) x = (a + u (M.red m σ⁻¹)) y := by
    have e' : F.proj (l (L.proj σ)) = β := by
      rw [← GField.res_proj hL, hl, GField.res_proj, e]
    have eq := carry (l (L.proj σ))⁻¹ σ⁻¹ (by rw [map_inv, map_inv, hl])
    rw [← eq]
    exact h _ e' x y
  exact ⟨s, ⟨u, a, fun σ e => hs σ ((proj_mem_fiber ..).mp e)⟩,
    fun σ e x y => (h σ e x y).trans (hs σ e x y).symm⟩

/-- Unroll the condition on a carrying field as a coefficient
system moved by a constant shear. Compare `Safe`. -/
lemma IsReading.coeff
    {C : Set K.G} {r : K.G → Piece D.lab E.lab}
    (hr : IsReading M m K C D E r)
    (carry : ∀ σ τ, K.proj σ = K.proj τ → M.red m σ = M.red m τ) :
    ∃ (a : D →+ E) (A : K.G → D →+ E),
      (∃ u : Matrix ι ι (ZMod (p^m)) →+ (D →+ E), ∀ σ, A (K.proj σ) = u (M.red m σ)) ∧
      ∀ β ∈ C, ∀ x y : D, r β x = r β y ↔ (a + A β⁻¹) x = (a + A β⁻¹) y := by
  obtain ⟨u,a,h⟩ := hr
  choose l hl using K.surjective_proj
  let A β := u (M.red m (l β))
  have hA σ : A (K.proj σ) = u (M.red m σ) :=
    congrArg u (carry _ σ (hl _))
  refine ⟨a, A, ⟨u, hA⟩, fun β e x y => ?_⟩
  obtain ⟨σ,rfl⟩ := K.surjective_proj β
  rw [← map_inv, hA]
  exact h σ e x y

end Coeff

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

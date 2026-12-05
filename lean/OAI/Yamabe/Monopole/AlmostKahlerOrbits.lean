module

public import OAI.Yamabe.Monopole.AlmostKahlerDef

namespace OAI

/-!
Sign and phase orbits of the forms in twisted almost-Kähler geometry are preserved by linear
pullback.
-/

set_option autoImplicit false

public section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[simp] theorem pull_q (L : E →L[ℝ] F) (a : TwistedAlmostKahler F) :
    (pull L a).q = a.q := rfl

theorem axis_pull (L : E →L[ℝ] F) (a : TwistedAlmostKahler F) :
    (pull L a).axis = Alternating.pull L '' a.axis := by
  simp only [axis, pull, Set.image_image]

@[simp] theorem pull_id (a : TwistedAlmostKahler E) :
    pull (.id ℝ E) a = a := by
  refine TwistedAlmostKahler.ext rfl ?_
  exact Set.image_id _

theorem pull_comp (L : F →L[ℝ] G) (K : E →L[ℝ] F) (a : TwistedAlmostKahler G) :
    pull (L ∘L K) a = pull K (pull L a) := by
  refine TwistedAlmostKahler.ext rfl ?_
  simp only [pull, Set.image_image]
  rfl

open scoped ComplexConjugate
variable {n : ℕ}

@[simp] theorem bar_apply (N : Alternating E ℂ n) (v : Fin n → E) :
    bar N v = conj (N v) := rfl

@[simp] theorem bar_bar (N : Alternating E ℂ n) : bar (bar N) = N := by
  ext v : 1
  simp

theorem bar_smul (z : ℂ) (N : Alternating E ℂ n) :
    bar (z • N) = conj z • bar N := by
  ext v : 1
  simp

theorem pull_bar (L : E →L[ℝ] F) (N : Alternating F ℂ n) :
    Alternating.pull L (bar N) = bar (Alternating.pull L N) := rfl

section orbit
variable (ω : Alternating E ℝ 2) (β : Alternating E ℂ 2) (N₀ N : Alternating E ℂ 3)

theorem mem_orbit : (ω, β, N₀, N) ∈ orbit ω β N₀ N :=
  ⟨1, norm_one, Or.inl (by simp)⟩

theorem mem_orbit_bar : (-ω, bar β, bar N₀, bar N) ∈ orbit ω β N₀ N :=
  ⟨1, norm_one, Or.inr (by simp)⟩

private theorem orbit_smul_subset (z : ℂ) (hz : ‖z‖ = 1) :
    orbit ω (z • β) (z • N₀) (z • N) ⊆ orbit ω β N₀ N := by
  rintro t ⟨w, hw, rfl | rfl⟩
  · exact ⟨w * z, by simp [hw, hz], Or.inl (by simp only [smul_smul])⟩
  · exact ⟨w * conj z, by simp [hw, hz], Or.inr (by simp only [bar_smul, smul_smul])⟩

theorem orbit_smul (z : ℂ) (hz : ‖z‖ = 1) :
    orbit ω (z • β) (z • N₀) (z • N) = orbit ω β N₀ N := by
  refine (orbit_smul_subset _ _ _ _ z hz).antisymm ?_
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  simpa only [inv_smul_smul₀ h0] using
    orbit_smul_subset ω (z • β) (z • N₀) (z • N) z⁻¹ (by simp [hz])

theorem orbit_bar :
    orbit (-ω) (bar β) (bar N₀) (bar N) = orbit ω β N₀ N := by
  ext t
  simp only [orbit, Set.mem_ofPred_eq, neg_neg, bar_bar, or_comm]

theorem orbit_eq_iff (ω' : Alternating E ℝ 2) (β' : Alternating E ℂ 2) (N₀' N' : Alternating E ℂ 3) :
    orbit ω' β' N₀' N' = orbit ω β N₀ N ↔
    (ω', β', N₀', N') ∈ orbit ω β N₀ N := by
  constructor
  · exact fun h => h ▸ mem_orbit _ _ _ _
  · rintro ⟨z, hz, h | h⟩ <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [orbit_smul _ _ _ _ _ hz, orbit_bar]

theorem image_orbit (L : F →L[ℝ] E) :
    (fun t => (Alternating.pull L t.1, Alternating.pull L t.2.1,
      Alternating.pull L t.2.2.1, Alternating.pull L t.2.2.2)) '' orbit ω β N₀ N =
    orbit (Alternating.pull L ω) (Alternating.pull L β) (Alternating.pull L N₀) (Alternating.pull L N) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl | rfl⟩, rfl⟩
    · exact ⟨z, hz, Or.inl rfl⟩
    · exact ⟨z, hz, Or.inr rfl⟩
  · rintro _ ⟨z, hz, rfl | rfl⟩
    · exact ⟨_, ⟨z, hz, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨z, hz, Or.inr rfl⟩, rfl⟩

theorem axis_of_formOrbit (a : TwistedAlmostKahler E) (h : a.formOrbit = orbit ω β N₀ N) :
    a.axis = {ω, -ω} := by
  rw [axis, h]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl | rfl⟩, rfl⟩ <;> simp
  · rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, mem_orbit ω β N₀ N, rfl⟩, ⟨_, mem_orbit_bar ω β N₀ N, rfl⟩⟩

end orbit

theorem axis_ofFrame (θ : E →L[ℝ] E4) (q : ℝ) (N₀ N : Alternating E ℂ 3) :
    (ofFrame θ q N₀ N).axis = {omega θ, -omega θ} :=
  axis_of_formOrbit _ _ _ _ _ rfl

@[simp] theorem ofFrame_q (θ : E →L[ℝ] E4) (q : ℝ) (N₀ N : Alternating E ℂ 3) :
    (ofFrame θ q N₀ N).q = q := rfl

theorem represents_ofFrame (θ : E →L[ℝ] E4) (q : ℝ) (N₀ N : Alternating E ℂ 3)
    (hθ : θ.IsInvertible) :
    Represents (gram θ) (ofFrame θ q N₀ N) θ N₀ N :=
  ⟨hθ, rfl, rfl⟩

variable {g : Gram E} {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4} {N₀ N : Alternating E ℂ 3}

theorem Represents.axis (h : Represents g a θ N₀ N) :
    a.axis = {omega θ, -omega θ} :=
  axis_of_formOrbit _ _ _ _ _ h.formOrbit

theorem Represents.mem (h : Represents g a θ N₀ N) :
    (omega θ, beta θ, N₀, N) ∈ a.formOrbit := by
  rw [h.formOrbit]
  exact mem_orbit ..

theorem Represents.ofFrame_eq (h : Represents g a θ N₀ N) :
    ofFrame θ a.q N₀ N = a :=
  TwistedAlmostKahler.ext rfl h.formOrbit.symm

theorem gram_comp (θ : F →L[ℝ] E4) (L : E →L[ℝ] F) :
    gram (θ ∘L L) = (gram θ).pull L := rfl

theorem Bound.mono {B B' C C' : ℝ} (h : Bound B C g a)
    (hB : 0 < B) (hB' : B ≤ B') (hC : C ≤ C') :
    Bound B' C' g a where
  q := Set.Icc_subset_Icc (inv_anti₀ hB hB') hB' h.q
  bare := h.bare.trans hC
  norm := h.norm.trans hB'
  p := h.p

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI

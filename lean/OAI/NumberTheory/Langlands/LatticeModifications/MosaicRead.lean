module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jac
public import OAI.NumberTheory.Langlands.LatticeModifications.PolygonPath
public import OAI.NumberTheory.Langlands.LatticeModifications.Inverts.Shift

/-!
# Reading the test in residue frames

On a downward polygon, suppose the matrices at z=0 are the inclusion
matrices in residue frames. Then

* vanishing of the test is equivalent to return,
* on a flag path the test Jacobian has image the strictly lowering
  endomorphisms upon using both endpoint frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Pointwise

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {L : Submodule R V} (H : Leg z π)

namespace Leg

variable {M : Type} [AddCommGroup M] [Module B M] {f : L →ₛₗ[π] M}

include H

lemma frame_surj (hf : IsBC f) : Function.Surjective f := by
  intro y
  obtain ⟨u, rfl⟩ := ((isBC_toChange π L).compare hf).surjective y
  obtain ⟨u, rfl⟩ := H.surj_change u
  exact ⟨u, ((isBC_toChange π L).compare_apply hf u).symm⟩

lemma frame_zero (hf : IsBC f) (u : L) :
    f u = 0 ↔ (u : V) ∈ z • L := by
  rw [← (isBC_toChange π L).compare_apply hf u,
    (isBC_toChange π L |>.compare hf).map_eq_zero_iff,
    (Tracks.bot H).mem, Submodule.mem_bot]

end Leg

namespace Polygon

variable {n : ℕ} {E : Type} {w : List (Step n E)} (b : Polygon w)
  (X : b.Vertex → Submodule R V)

/-- Frames compatible with residue input gauges at the steps. -/
structure Read (π : R →+* B) (x : Input w B) where
  anti : Antitone X
  frame (v : b.Vertex) : X v →ₛₗ[π] Fin n → B
  bc (v : b.Vertex) : IsBC (frame v)
  arrow (i : b.Edge) (u : V) (hu : u ∈ X i.succ) :
    Matrix.toLin' (b.arrow 0 x i) (frame i.succ ⟨u,hu⟩) =
      frame i.castSucc ⟨u,anti Fin.castSucc_lt_succ.le hu⟩

namespace Read

variable {b X} {x : Input w B} (r : b.Read X π x)
  (v : b.Vertex)

lemma pre (u : V) (hu : u ∈ X v) :
    Matrix.toLin' (b.pre 0 x v) (r.frame v ⟨u,hu⟩) =
      r.frame 0 ⟨u,r.anti (Fin.zero_le _) hu⟩ := by
  induction v using Fin.induction with
  | zero => rw [pre_zero, Matrix.toLin'_one]; rfl
  | succ i ih =>
    rw [pre_succ, Matrix.toLin'_mul, LinearMap.comp_apply, r.arrow, ih]

lemma suf (u : V) (hu : u ∈ X (Fin.last _)) :
    Matrix.toLin' (b.suf 0 x v) (r.frame (Fin.last _) ⟨u,hu⟩) =
      r.frame v ⟨u,r.anti (Fin.le_last _) hu⟩ := by
  induction v using Fin.reverseInduction with
  | last => rw [suf_last, Matrix.toLin'_one]; rfl
  | cast i ih => rw [suf_cast, Matrix.toLin'_mul, LinearMap.comp_apply, ih, r.arrow]

include H r in
lemma test_zero :
    b.test 0 x = 0 ↔ X (Fin.last _) ≤ z • X 0 := by
  rw [test, ← Matrix.toLin'.map_eq_zero_iff]
  constructor
  · intro he u hu
    refine (H.frame_zero (r.bc 0) ⟨u,r.anti (Fin.zero_le _) hu⟩).mp ?_
    rw [← r.pre _ u hu, he]
    rfl
  · intro he
    apply LinearMap.ext
    intro y
    obtain ⟨⟨u, hu⟩,rfl⟩ := H.frame_surj (r.bc (Fin.last _)) y
    rw [r.pre]
    exact (H.frame_zero (r.bc 0) _).mpr (he hu)

/-- Identify a frame with any base lattice linked by a linear equivalence. -/
def identify (s : L ≃ₗ[R] X v) : (Fin n → B) ≃ₗ[B] Change π L :=
  ((r.bc v).comp (IsBC.equiv s)).compare (isBC_toChange π L)

lemma identify_apply (s : L ≃ₗ[R] X v) (u : L) :
    r.identify v s (r.frame v (s u)) = toChange π L u :=
  ((r.bc v).comp (IsBC.equiv s)).compare_apply _ u

variable (F : FlagPoint B (Change π L) b.wt)
    (hF : ∀ v : b.Vertex, Tracks (X v) (F.F v))
    (e₀ e₁ : (Fin n → B) ≃ₗ[B] Change π L)
    (h₀ : ∀ u : L, ∀ hu, e₀ (r.frame 0 ⟨u,hu⟩) = toChange π L u)
    (h₁ : ∀ u : L, ∀ hu, e₁ (r.frame (Fin.last _) ⟨z • (u : V),hu⟩) = toChange π L u)

include h₀ hF

lemma head_frame (u : X v) :
    b.head 0 x e₀ v (r.frame v u) = toChange π L ⟨u,(hF v).le u.property⟩ := by
  rcases u with ⟨u,hu⟩
  rw [head, LinearMap.comp_apply, r.pre]
  exact h₀ ⟨u,(hF v).le hu⟩ _

include H

lemma range_head : (b.head 0 x e₀ v).range = F.F v := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨u,rfl⟩ := H.frame_surj (r.bc v) y
    rw [r.head_frame v F hF e₀ h₀]
    exact ((hF v).mem _).mp u.property
  · intro a ha
    obtain ⟨u,rfl⟩ := H.surj_change a
    have hu := ((hF v).mem u).mpr ha
    exact ⟨_,r.head_frame v F hF e₀ h₀ ⟨u,hu⟩⟩

omit h₀
include h₁

lemma tail_value (u : L) :
    ∃ hu, b.tail 0 x e₁ v (toChange π L u) = r.frame v ⟨z • (u : V),hu⟩ := by
  have hu : z • (u : V) ∈ X (Fin.last _) :=
    (Tracks.bot H).mono (hF _) bot_le ⟨_,u.property,rfl⟩
  rw [tail, LinearMap.comp_apply, ← h₁ u hu, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact ⟨_, r.suf v _ hu⟩

variable (h : Inverts z V)
include h h₀

lemma compatible : b.Compatible 0 x e₀ e₁ F where
  range v := r.range_head H v F hF e₀ h₀
  ker v := by
    apply Submodule.ext
    intro a
    obtain ⟨u,rfl⟩ := H.surj_change a
    obtain ⟨hu, he⟩ := r.tail_value H v F hF e₁ h₁ u
    rw [← (hF v).mem, LinearMap.mem_ker, he, H.frame_zero (r.bc v)]
    exact ⟨fun ⟨y,hy,hy'⟩ => (h.injective hy') ▸ hy, fun hu => ⟨_,hu,rfl⟩⟩
  exact v := by
    intro y
    constructor
    · obtain ⟨⟨u,hu⟩,rfl⟩ := H.frame_surj (r.bc v) y
      rw [r.head_frame v F hF e₀ h₀, ← Submodule.mem_bot (R := B), ← (Tracks.bot H).mem]
      rintro ⟨a, ha, (e : z • a = u)⟩
      subst u
      obtain ⟨_,he⟩ := r.tail_value H v F hF e₁ h₁ ⟨a,ha⟩
      exact ⟨_,he⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨u,rfl⟩ := H.surj_change a
      obtain ⟨_,he⟩ := r.tail_value H v F hF e₁ h₁ u
      rw [he, r.head_frame v F hF e₀ h₀, ← Submodule.mem_bot (R := B), ← (Tracks.bot H).mem]
      exact ⟨_,u.property,rfl⟩

end Read
end Polygon
end OAI.NumberTheory.Langlands.LatticeModifications

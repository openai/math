module

public import OAI.NumberTheory.Langlands.GM.Shape.Word
public import OAI.NumberTheory.Langlands.GM.Orth

/-!
# Word subspaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM.Shape

open Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

variable (s : Shape ι J) (G : Subgroup ((Matrix ι ι ℂ)ˣ)) {U : Submodule ℂ (J → ℂ)}

def Stable (U : Submodule ℂ (J → ℂ)) : Prop :=
  ∀ g ∈ G, ∀ v ∈ U, s.act g *ᵥ v ∈ U

def span (S : Set (J → ℂ)) : Submodule ℂ (J → ℂ) :=
  Submodule.span ℂ {w | ∃ g ∈ G, ∃ v ∈ S, s.act g *ᵥ v = w}

lemma mem_span {S : Set (J → ℂ)} {v : J → ℂ} (hv : v ∈ S) : v ∈ s.span G S :=
  Submodule.subset_span ⟨1,G.one_mem,v,hv,by rw [act_one, one_mulVec]⟩

lemma stable_span (S : Set (J → ℂ)) : s.Stable G (s.span G S) := by
  intro g hg v hv
  unfold span at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,w,hw,rfl⟩ := h
    exact Submodule.subset_span ⟨_, G.mul_mem hg ha, w, hw, by rw [act_mul,mulVec_mulVec]⟩
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [mulVec_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ _ h

variable {s G}

lemma span_le {S} (h : ∀ g ∈ G, ∀ v ∈ S, s.act g *ᵥ v ∈ U) : s.span G S ≤ U :=
  Submodule.span_le.mpr (by rintro _ ⟨g,hg,v,hv,rfl⟩; exact h g hg v hv)


lemma Stable.span_le {S : Set (J → ℂ)} (h : s.Stable G U) (hS : S ⊆ U) : s.span G S ≤ U :=
  Shape.span_le fun g hg _ hv => h g hg _ (hS hv)

lemma Stable.ort (h : s.Stable G U) (hs : ∀ g ∈ G, star g ∈ G) :
    s.Stable G (GM.ort U) :=
  fun g hg _ hv => mulVec_mem_ort U (by rw [← act_star]; exact h _ (hs _ hg)) hv

lemma Stable.comm (h : s.Stable G U) (hs : ∀ g ∈ G, star g ∈ G) {g : Aˣ} (hg : g ∈ G) :
    Commute (s.act g) (ortProj U) :=
  comm_ortProj U (h g hg) (by rw [← act_star]; exact h _ (hs _ hg))

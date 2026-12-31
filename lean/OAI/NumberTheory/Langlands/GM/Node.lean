module

public import OAI.NumberTheory.Langlands.GM.TorSpan
public import OAI.NumberTheory.Langlands.GM.Shape.WordSpace

/-!
# Weight projection on words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

namespace Shape
variable (s : Shape ι J) {v : J → ℂ} {U : Submodule ℂ (J → ℂ)} {w μ : Weight G}


def play (g : Aˣ) : Module.End ℂ (J → ℂ) := (s.act g).mulVecLin

lemma play_mul (g k : Aˣ) (v) : s.play (g*k) v = s.play g (s.play k v) := by
  simp [play, act_mul]

@[simp] lemma play_one (v) : s.play 1 v = v := by simp [play, act_one]

lemma play_inv (g : Aˣ) (v) : s.play g⁻¹ (s.play g v) = v := by simp [← play_mul]

lemma play_injective (g : Aˣ) : Function.Injective (s.play g) :=
  Function.LeftInverse.injective (s.play_inv g)

lemma play_tor (t : Tor G) (v j) : s.play (torPoint t) v j = t (s.grade G j) * v j := by
  simp [play,act_tor,mulVec_diagonal]

def slice (w : Weight G) : Module.End ℂ (J → ℂ) where
  toFun v j := if s.grade G j = w then v j else 0
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

lemma slice_apply (w : Weight G) (v j) :
    s.slice w v j = if s.grade G j = w then v j else 0 := rfl

def Node (w : Weight G) (v : J → ℂ) : Prop :=
  ∀ j, v j ≠ 0 → s.grade G j = w

lemma node_slice (w : Weight G) (v) : s.Node w (s.slice w v) := by
  intro j h
  rw [slice_apply] at h
  split at h <;> trivial

def scores (G : Subgroup Aˣ) : Finset (Weight G) :=
  Finset.univ.image (s.grade G)

lemma play_scores (t : Tor G) (v) :
    s.play (torPoint t) v = ∑ w ∈ s.scores G, t w • s.slice w v := by
  ext j
  simp [play_tor, slice_apply, scores]

lemma slice_sum (G : Subgroup Aˣ) (v) : ∑ w ∈ s.scores G, s.slice w v = v := by
  simpa using (s.play_scores (1 : Tor G) v).symm

variable {s}

lemma not_score (h : w ∉ s.scores G) : s.slice w = 0 := by
  ext v j
  simp [slice_apply, show s.grade G j ≠ w from
    fun e => h (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩)]

lemma slice_mem (h : ∀ t : Tor G, s.play (torPoint t) v ∈ U) (w : Weight G) :
    s.slice w v ∈ U := by
  by_cases he : w ∈ s.scores G
  · exact wt_coeff_mem _ (fun w => s.slice w v) U
      (fun t => (s.play_scores t v) ▸ h t) w he
  simp [not_score he]

lemma node_iff : s.Node w v ↔
    ∀ t : Tor G, s.play (torPoint t) v = t w • v := by
  constructor
  · intro h t
    ext j
    by_cases e : v j = 0
    · simp [play_tor,e]
    simp [play_tor,h j e]
  · intro h j e
    apply wt_ext_tor
    intro t
    have H := congrFun (h t) j
    rw [play_tor] at H
    exact mul_right_cancel₀ e H

lemma Node.tor (hv : s.Node w v) (t : Tor G) : s.play (torPoint t) v = t w • v :=
  node_iff.mp hv t

lemma Node.slice_eq (hv : s.Node w v) : s.slice w v = v := by
  ext j
  by_cases e : v j = 0
  · simp [slice_apply,e]
  simp [slice_apply,hv j e]

lemma Node.slice_ne (hv : s.Node w v) (hne : w ≠ μ) : s.slice μ v = 0 := by
  ext j
  by_cases e : v j = 0
  · simp [slice_apply,e]
  simp [slice_apply,hv j e,hne]

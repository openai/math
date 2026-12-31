module

public import OAI.NumberTheory.Langlands.GM.Palette
public import OAI.NumberTheory.Langlands.GM.FlameSpan

/-!
# Trace palette
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

namespace Shape
variable (s : Shape ι J) {v : J → ℂ} {U : Submodule ℂ (J → ℂ)} {w μ : Weight G}


open LAG
local notation "V" => (J → ℂ)

variable (U)

def compress : Module.End ℂ V →ₗ[ℂ] Module.End ℂ U where
  toFun f := U.projectionOnto _ (ort_isCompl U) ∘ₗ f ∘ₗ U.subtype
  map_add' _ _ := LinearMap.ext fun x => by simp
  map_smul' _ _ := LinearMap.ext fun x => by simp

omit [DecidableEq J] in
lemma compress_apply (f : Module.End ℂ V) (x : U) (hx : f x.val ∈ U) :
    (compress U f x).val = f x.val :=
  congrArg Subtype.val ((Submodule.projectionOnto_apply_left (ort_isCompl U) ⟨_,hx⟩))

def meter := LinearMap.trace ℂ U ∘ₗ compress U

def song (g : Aˣ) := meter U (s.play g)

lemma reg_song : Regular ℂ (s.song U) :=
  s.regular_act.linear (meter U ∘ₗ mulVecBilin ℂ ℂ)

def lyrics (G : Subgroup Aˣ) : Palette G (s.song U) where
  s := s.scores G
  paint w g := meter U (s.slice w ∘ₗ s.play g)
  reg w := s.regular_act.linear
    (meter U ∘ₗ (LinearMap.llcomp ℂ V V V (s.slice w)) ∘ₗ mulVecBilin ℂ ℂ)
  sum t g _ := by
    have e : s.play (torPoint t * g) =
        ∑ w ∈ s.scores G, t w • (s.slice w ∘ₗ s.play g) := by
      apply LinearMap.ext
      intro x
      rw [play_mul, play_scores, LinearMap.sum_apply]
      rfl
    rw [song,e,map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

omit [DecidableEq J] in
lemma meter_zero (f : Module.End ℂ V) (h : ∀ x ∈ U, f x = 0) :
    meter U f = 0 := by
  have e : compress U f = 0 := LinearMap.ext fun x => by simp [compress,h _ x.prop]
  exact show LinearMap.trace ℂ U (compress U f) = 0 by rw [e,map_zero]

omit [DecidableEq J] in
lemma meter_rank_one (f : Module.End ℂ V) (hv : v ∈ U) (hne : v ≠ 0) (z : ℂ)
    (he : f v = z • v) (h : ∀ x ∈ U, f x ∈ Submodule.span ℂ {v}) :
    meter U f = z := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  let M := L ∘ₗ f ∘ₗ U.subtype
  have e : compress U f = M.smulRight ⟨v,hv⟩ := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h _ x.prop)
    rw [compress_apply _ _ _ (ha ▸ U.smul_mem a hv)]
    change f x.val = L (f x.val) • v
    rw [← ha,map_smul,hL,smul_eq_mul,mul_one]
  change LinearMap.trace ℂ U (compress U f) = _
  rw [e, LinearMap.trace_smulRight]
  change L (f v) = _
  rw [he,map_smul,hL,smul_eq_mul,mul_one]

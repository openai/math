/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Game.Jitter

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

variable (d : Recipe) (q : Strip) (j : ℕ) {G : Scale} {κC : HX.Sig G} {C : HX G κC}
set_option synthInstance.maxSize 4096

/-- Clip half-width unit, before dither factor. -/
def halfWidth := δ d q * (2*q.C)

lemma half_pos : 0 < halfWidth d q :=
  mul_pos (δ_pos d q) (by cash [q.clip])

/-- Phase for first clip. -/
@[internal] def ask (ε : ℝˢ) : Paint lane :=
  ★[c := color d q](fun i => ε / d.N * (-2 * c i))

/-- Phase for dither clip. -/
@[internal] def murmur (ε : ℝˢ) : Paint lane :=
  ★[u := jitterU](fun i => ε / d.N * (-2 * d.η * u i))

/-- Half-width for dither clip. -/
@[internal] def lip : Paint lane :=
  ★[u := jitterU](fun i => halfWidth d q * |u i|)

lemma ask_eq (ε) (i) : ask d q ε i = ε / std (d.N:ℝ) * (-2 * color d q i) := by
  standardize; norm_num
lemma murmur_eq (ε) (i) : murmur d ε i = ε / std (d.N:ℝ) * (-2 * std d.η * jitterU i) := by
  standardize; norm_num
lemma lip_eq (i) : lip d q i = std (halfWidth d q) * |jitterU i| := by standardize; rfl

variable (ε : ℝˢ) {S : Obj.{0}} [HIdx S] [Nonempty S] {X : C.Obj}
variable (b : Board S X) (f : S ⟶ᵢ lane) (Y : X.Flag) (Z : Paint S → X.Flag) (P : X.Flag)

def spinVote : X.Flag :=
  let U := icomp (lip d q) f
  let V := Z (icomp (ask d q ε) f)
  let W := Z (icomp (murmur d ε) f)
  let A := (V ⊔ Y.shift (-std (halfWidth d q))) ⊓ Y.shift (std (halfWidth d q))
  let B := (W ⊔ (Y + b.stripe (-U))) ⊓ (Y + b.stripe U)
  A.seg B (1/2)

def vote : X.Flag :=
  spinVote d q ε b f Y Z + P.scale (std (rampAmt d q j))

@[legal] theorem legal_spinVote : Legal (@spinVote d q G _ C) := by unfold spinVote; legal
@[legal] theorem legal_vote : Legal (@vote d q j G _ C) := by unfold vote; legal

lemma lip_bounds (i) : 0 ≤ lip d q i ∧ lip d q i ≤ std (halfWidth d q) := by
  rw [lip_eq]
  have h : 0 ≤ std (halfWidth d q) := by standardize; exact (half_pos ..).le
  exact ⟨mul_nonneg h (abs_nonneg _), mul_le_of_le_one_right h (u_abs _)⟩

lemma lip_finite (i) : lip d q i ≼ 1 := by trop [lip_bounds d q i]

omit [Nonempty S] in
lemma lip_printable (large : QS 400000 < G) :
    Printable G (icomp (lip d q) f) ∧ Printable G (-(icomp (lip d q) f)) := by
  have cap : (comb : ℝˢ)*2 ≤ G.v := by rtrop
  constructor
  · constructor
    · refine (tones_le _ f ?_).trans cap
      intro i j hu _
      rw [icomp_apply, icomp_apply, lip_eq, lip_eq, hu]
    · intro i
      rw [icomp_apply]
      rtrop [lip_finite d q (f i)]
  · have eq (i) : (-icomp (lip d q) f) i = -lip d q (f i) := by standardize; rfl
    constructor
    · refine (tones_le _ f ?_).trans cap
      intro i j hu _
      rw [eq,eq,lip_eq,lip_eq,hu]
    · intro i
      rw [eq]
      rtrop [lip_finite d q (f i)]

lemma ask_le (i) : |ask d q ε i| ≤ 2*|ε| := by
  have h : (1:ℝˢ) ≤ std (d.N:ℝ) := by standardize; exact d.casts
  rw [ask_eq]
  cash [h,color_sign d q i]

lemma murmur_le (i) : |murmur d ε i| ≤ 2*|ε| := by
  have h : (1:ℝˢ) ≤ std (d.N:ℝ) := by standardize; exact d.casts
  have h' : |std d.η| ≤ 1 := by standardize; exact (abs_of_pos d.jitter).le.trans (d.small.trans (by norm_num))
  rw [murmur_eq]
  rw [abs_mul, abs_mul, abs_mul, abs_div]
  calc
    _ ≤ |ε| * (2*1*1) := mul_le_mul (by cash [h]) (by gcongr <;> cash [h',u_abs i])
      (by positivity) (abs_nonneg _)
    _ = _ := by ring

end OAI.NumberTheory.RankCircuits.Prism

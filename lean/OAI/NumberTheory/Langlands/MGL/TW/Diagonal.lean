module

public import OAI.NumberTheory.Langlands.MGL.TW.Summability
import OAI.NumberTheory.Langlands.MGL.BinaryK
import OAI.NumberTheory.Langlands.MGL.BinaryMap
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas

/-!
# Application of the diagonal bound criterion

Diagonal bounds for Whittaker functions times Schwartz row tests, with
uniformity for families. Adjacent ranks follow by restriction (row fixed).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.TW

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" n:max => MGL n (Adele F)
local notation "Ψ" => AddCharacter (Adele F)
local notation "Row" n:max => Fin n → Adele F

def FamilyDecay {ι : Type} (W : ι → G n → ℂ) : Prop :=
  ∃ d, ∀ J, ∃ C, 0 < C ∧ ∀ i, GlobalDecayEstimate (W i) d J C

theorem FamilyDecay.unit {W : G n → ℂ} (h : GlobalDecay W) :
    FamilyDecay (fun _ : Unit => W) := by
  simpa only [FamilyDecay,GlobalDecay,forall_const] using h

theorem FamilyDecay.one {ι : Type} {W : ι → G n → ℂ} (h : FamilyDecay W) (i : ι) :
    GlobalDecay (W i) :=
  let ⟨d,hd⟩ := h
  ⟨d,fun J => let ⟨_,hc,H⟩ := hd J; ⟨_,hc,H i⟩⟩

theorem diag_alg {W φ R D V δ X Y Z : ℝ} {d e : ℕ}
    (hD : 0 < D) (hW : 0 ≤ W) (hφ : 0 ≤ φ) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hV : 0 ≤ V)
    (hw : W * R ≤ X * D^d) (hv : φ * V ≤ Y)
    (h : D^(e+d) * δ ≤ R * V * Z) :
    W * φ * D^e * δ ≤ X * Y * Z := by
  refine le_of_mul_le_mul_right ?_ (pow_pos hD d)
  calc
    _ = (W * φ) * (D^(e+d) * δ) := by rw [pow_add]; ring
    _ ≤ (W * φ) * (R * V * Z) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (W * R) * (φ * V) * Z := by ring
    _ ≤ (X * D^d) * Y * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw hv (by positivity) (by positivity)) hZ
    _ = _ := by ring

theorem diag_equal {ι : Type} {W : ι → G n → ℂ} (h : FamilyDecay W) (e : ℕ) :
    ∃ B : ℝ, ∀ s ≥ B, ∀ Φ, Adele.Rapid Φ → ∃ C, 0 < C ∧ ∀ i,
      DiagonalBound (fun g => W i g * Φ (lastRow g)) e s C := by
  obtain ⟨d,hd⟩ := h
  refine ⟨(e+d : ℕ),fun s hs Φ hΦ => ?_⟩
  let m := order n s
  obtain ⟨X,hX,hW⟩ := hd (n*m)
  obtain ⟨Y,hY,hΦ'⟩ := hΦ m
  have hZ : 0 < cost F n ^ m := pow_pos cost_pos _
  refine ⟨_,mul_pos (mul_pos hX hY) hZ,fun i a k => ?_⟩
  rw [norm_mul]
  exact diag_alg (D_pos _) (norm_nonneg _) (norm_nonneg _) hX.le hZ.le
    (pow_nonneg (V_pos _).le _) (hW i a k) (hΦ' _) (bound_pow a k _ s hs)

theorem whit_eq {ψ : Ψ} {W : G n → ℂ} (h : ψ.IsWhittaker W)
    (Φ : (Row n) → ℂ) :
    ψ.IsWhittaker (fun g => W g * Φ (lastRow g)) := by
  intro u g
  dsimp only
  rw [h,lastRow_mul, mem_mirab.mp (unip_le_mirab u.property),mul_assoc]
  rfl

theorem uniform [Geometry F] [HaveUnipotentDHaar F]
    {ψ : Ψ} {ι : Type} {W : ι → G n → ℂ}
    (h : FamilyDecay W) (hw : ∀ i, ψ.IsWhittaker (W i)) (d : ℕ) :
    ∃ B : ℝ, ∀ s ≥ B, ∀ Φ, Adele.Rapid Φ → ∃ C, 0 < C ∧ ∀ i,
      NCompactBound (fun g => W i g * Φ (lastRow g)) ∧
      ∀ g, qheight g ^ d * thetaAbs (W i) Φ g * detNorm g ^ s ≤ C := by
  obtain ⟨e,he⟩ := criterion (n := n) ψ d
  obtain ⟨B,hB⟩ := diag_equal h e
  refine ⟨B,fun s hs Φ hΦ => ?_⟩
  obtain ⟨_,hc,hf⟩ := hB s hs Φ hΦ
  obtain ⟨_,hc',hf'⟩ := he s _ hc
  exact ⟨_,hc',fun i => hf' _ (whit_eq (hw i) Φ) (hf i)⟩

theorem seed [Geometry F] [HaveUnipotentDHaar F]
    {ψ : Ψ} {f : G n → ℂ} (hc : Continuous f) (hw : ψ.IsWhittaker f)
    (h : ∀ e, ∃ B : ℝ, ∀ s ≥ B, ∃ C, 0 < C ∧ DiagonalBound f e s C) :
    StrongThetaSeed ψ f := by
  have hd (d : ℕ) : ∃ B : ℝ, ∀ s ≥ B, ∃ C, 0 < C ∧ NCompactBound f ∧
      ∀ g, qheight g ^ d * nSeriesAbs f g * detNorm g ^ s ≤ C := by
    obtain ⟨e,he⟩ := criterion (n := n) ψ d
    obtain ⟨B,hB⟩ := h e
    refine ⟨B,fun s hs => ?_⟩
    obtain ⟨_,hc',hf⟩ := hB s hs
    obtain ⟨_,hc'',h'⟩ := he s _ hc'
    exact ⟨_,hc'',h' f hw hf⟩
  refine ⟨hw,hc,?_,fun d => ?_⟩
  · obtain ⟨B,hB⟩ := hd 0
    obtain ⟨_,_,hb,_⟩ := hB B le_rfl
    exact hb
  · obtain ⟨B,hB⟩ := hd d
    refine ⟨B,fun s hs => ?_⟩
    obtain ⟨_,hc',_,hb⟩ := hB s hs
    exact ⟨_,hc',hb⟩

theorem diag_single {W : G n → ℂ} (h : GlobalDecay W)
    {Φ : (Row n) → ℂ} (hΦ : Adele.Rapid Φ) (e : ℕ) :
    ∃ B : ℝ, ∀ s ≥ B, ∃ C, 0 < C ∧
      DiagonalBound (fun g => W g * Φ (lastRow g)) e s C := by
  obtain ⟨B,hB⟩ := diag_equal (FamilyDecay.unit h) e
  exact ⟨B,fun s hs =>
    let ⟨_,hc,hc'⟩ := hB s hs Φ hΦ
    ⟨_,hc,hc' ()⟩⟩

/-! ## Adjacent ranks -/

-- As in Arch.Estimate.
theorem diag_next {R : Type} [CommRing R] (a : Fin n → Rˣ) :
    embedUL (Nat.le_succ n) (diag a) = diag (Fin.snoc a 1) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [embedUL_apply]
  · simp [embedUL_apply, Ne.symm (Fin.castSucc_ne_last _)]
  · simp [embedUL_apply]
  · simp [embedUL_apply_castSucc, Matrix.diagonal_apply]

theorem D_next (a : Fin n → Idele F) :
    diagWeightGlobal (Fin.snoc a 1) = diagWeightGlobal a := by
  unfold diagWeightGlobal
  refine finprod_congr fun v => ?_
  have he : (fun i => (Fin.snoc a 1 : Fin (n+1) → Idele F) i v) =
      Fin.snoc (fun i => a i v) 1 := by
    funext i; cases i using Fin.lastCases <;> simp
  rw [he,diagWeight_snoc]
  simp

theorem embed_k {m : ℕ} (h : m ≤ n) (k : adelK m F) :
    embedUL h k.val ∈ adelK n F := by
  refine mem_adelK.mpr fun v => ?_
  have e : eval v (embedUL h k.val) = embedUL h (eval v k.val) :=
    map_embedUL (Adele.eval v).toRingHom _ _
  rw [e,embedUL_mem_maxK]
  exact mem_adelK.mp k.property v

theorem bound_next {f : G (n+1) → ℂ} {d : ℕ} {s C : ℝ}
    (hf : DiagonalBound f d s C) :
    DiagonalBound (fun g => f (embedUL n.le_succ g)) d s C := by
  intro a k
  have h := hf (Fin.snoc a 1) ⟨_,embed_k n.le_succ k⟩
  have hδ : detNorm (embedUL n.le_succ (diag a)) = detNorm (diag a) :=
    congrArg uvol (det_embedUL n.le_succ (diag a))
  rwa [D_next, ← diag_next,hδ, ← map_mul] at h

theorem rapid_at (x : Row n) :
    ∃ Φ, Adele.Rapid Φ ∧ Φ x = 1 := by
  classical
  let Φ (y) : ℂ := if y = x then 1 else 0
  refine ⟨Φ,fun d => ⟨_,pow_pos (V_pos x) d,fun y => ?_⟩,ite_eq_left rfl⟩
  by_cases h : y = x
  · simp [Φ,h]
  · simpa [Φ,h] using (pow_pos (V_pos x) d).le

theorem adj [Geometry F] [HaveUnipotentDHaar F]
    {ψ : Ψ} {W : G (n+1) → ℂ} (h : IsGoodWhittaker ψ W) :
    StrongThetaSeed ψ (fun g => W (embedUL n.le_succ g)) := by
  refine seed (h.continuous.comp (continuous_embedUL _)) ?_ (fun e => ?_)
  · intro u g
    dsimp only
    rw [map_mul, h.whittaker.eq ((embedUL_mem_unip ..).mpr u.property),simpleSum_embedUL]
    rfl
  · obtain ⟨Φ,hΦ,hx⟩ := rapid_at (eLast (n+1) (Adele F))
    obtain ⟨B,hB⟩ := diag_single h.decay hΦ e
    refine ⟨B,fun s hs => ?_⟩
    obtain ⟨_,hc,hc'⟩ := hB s hs
    refine ⟨_,hc,?_⟩
    have he : ∀ g, lastRow (embedUL n.le_succ (g : G n)) = eLast (n+1) (Adele F) :=
      fun g => mem_mirab.mp (embedUL_mem_mirab _ g (Nat.lt_succ_self _))
    simpa only [he,hx,mul_one] using bound_next hc'

end OAI.NumberTheory.Langlands.MGL.TW

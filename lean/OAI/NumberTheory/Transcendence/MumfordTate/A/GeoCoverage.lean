module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-!
# Coverage and unicity for geometric expressions
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective
open Groups MumfordTate

variable {K : IntermediateField ℚ ℂ}

namespace GeoExpr

lemma unique {i : EFI} (e : GeoExpr K i) {X Y : Sys K i}
    (hX : e.Fits X) (hY : e.Fits Y) :
    X.IsHom Y 1 := by
  induction e with
  | leaf Z | unit =>
      rw [Fits] at hX hY
      rw [hX, hY]
      exact RSys.isHom_id _
  | sum e f a b =>
      obtain ⟨_, _, hX, hX', rfl⟩ := hX
      obtain ⟨_, _, hY, hY', rfl⟩ := hY
      simpa using (a hX hY).sum (b hX' hY')
  | tens e f a b =>
      obtain ⟨_, _, hX, hX', rfl⟩ := hX
      obtain ⟨_, _, hY, hY', rfl⟩ := hY
      simpa using (a hX hY).tens (b hX' hY')
  | dual e a =>
      obtain ⟨_, hX, rfl⟩ := hX
      obtain ⟨_, hY, rfl⟩ := hY
      simpa using (a hY hX).dual
  | sub e b a =>
      obtain ⟨_, hX, mx⟩ := hX
      obtain ⟨_, hY, my⟩ := hY
      apply my.1.cancel_left my.2
      simpa using (a hX hY).comp mx.1
  | quot e b a =>
      obtain ⟨_, hX, mx⟩ := hX
      obtain ⟨_, hY, my⟩ := hY
      apply mx.1.cancel_right mx.2
      simpa using my.1.comp (a hX hY)

variable [NumberField K] {seed : SysData}

lemma input_can_fin {i : EFI} {e : GeoExpr K i} (he : Can (e.input seed)) :
    Can (finData i) := by
  rw [input.eq_def] at he
  exact he.left

section

variable {n m : Type} [DecidableEq n] [Fintype n] [ERep n]
    [DecidableEq m] [Fintype m] [ERep m]

omit [NumberField K] in
lemma can_dRMat (hK : ∀ x : K, Eff x) (hn : Can (finData n)) (hm : Can (finData m))
    {X : Sys K n} {Y : Sys K m} {b : Matrix m n ℚ}
    (h : X.IsHom Y (b.map (algebraMap ℚ ℂ))) : Can (dRMat X Y b) := by
  obtain ⟨A, hA⟩ := isRationalPoint_matrix_iff_range.mp h.rat_dR
  exact can_eFind_iff.mpr ⟨A, hA, (eff_pi_finite hm (A ·)).mpr
    fun i => (eff_pi_finite hn (A i)).mpr fun _ => hK _⟩

end

lemma can_frames_iff (hK : ∀ x : K, Eff x) {i : EFI}
    (e : GeoExpr K i) (X : Sys K i) (he : Can (e.input seed)) :
    Can (e.frames X) ↔ e.Fits X := by
  induction e with
  | leaf | unit => simp [Fits, frames, can_ensureE_iff, can_idleE']
  | sum e f a b | tens e f a b =>
      rw [input] at he
      simp only [Fits, frames, can_eSome_iff, can_ensureE_iff, can_eBoth_iff,
        fun Y => a Y he.right.right.left, fun Z => b Z he.right.right.right]
      refine exists_congr fun _ => exists_congr fun _ => ⟨And.left, fun h => ⟨h,h.1,h.2.1⟩⟩
  | dual e a =>
      rw [input] at he
      simp only [Fits, frames, can_eSome_iff, can_ensureE_iff, fun Y => a Y he.right.right]
      exact exists_congr fun _ => ⟨And.left, fun h => ⟨h,h.1⟩⟩
  | sub e b a =>
      rw [input] at he
      simp only [Fits, frames, can_eSome_iff, can_ensureE_iff, can_eBoth_iff,
        fun Y => a Y he.right.right.left]
      exact exists_congr fun _ => ⟨And.left, fun h => ⟨h, h.1,
        can_dRMat hK he.left (input_can_fin he.right.right.left) h.2.1⟩⟩
  | quot e b a =>
      rw [input] at he
      simp only [Fits, frames, can_eSome_iff, can_ensureE_iff, can_eBoth_iff,
        fun Y => a Y he.right.right.left]
      exact exists_congr fun _ => ⟨And.left, fun h => ⟨h, h.1,
        can_dRMat hK (input_can_fin he.right.right.left) he.left h.2.1⟩⟩

end GeoExpr

/-- System admits data in some finite representation. -/
def admitsData (D : SysData) : GeoPred := fun _ _ n _ _ X =>
  ∃ _ : ERep n, Can (finData n) ∧ Can (D _ X)

variable [NumberField K] {seed : SysData}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open GeoExpr

lemma fits_generated {i : EFI} {e : GeoExpr K i} (he : Can (e.input seed))
    {X : Sys K i} (hf : e.Fits X) : (admitsData seed K).Generate X := by
  have h := RSys.Pred.tensorClosed_generate (admitsData seed K)
  induction e with
  | leaf =>
      rw [Fits] at hf
      rw [input] at he
      subst X
      apply RSys.Pred.le_generate (admitsData seed K)
      exact ⟨inferInstance, he.left, he.right.right⟩
  | unit =>
      rw [Fits] at hf
      exact hf.symm ▸ h.unit
  | sum _ _ a b =>
      obtain ⟨_, _, h₁, h₂, rfl⟩ := hf
      rw [input] at he
      exact h.sum (a he.right.right.left h₁) (b he.right.right.right h₂)
  | tens _ _ a b =>
      obtain ⟨_, _, h₁, h₂, rfl⟩ := hf
      rw [input] at he
      exact h.tens (a he.right.right.left h₁) (b he.right.right.right h₂)
  | dual _ a =>
      obtain ⟨_, h₁, rfl⟩ := hf
      rw [input] at he
      exact h.dual (a he.right.right h₁)
  | sub _ _ a =>
      obtain ⟨_, h₁, h₂⟩ := hf
      rw [input] at he
      exact h.mono (a he.right.right.left h₁) h₂.1 h₂.2
  | quot _ _ a =>
      obtain ⟨_, h₁, h₂⟩ := hf
      rw [input] at he
      exact h.epi (a he.right.right.left h₁) h₂.1 h₂.2

lemma can_made_iff (hK : ∀ x : K, Eff x) [ERep n] {X : Sys K n} :
    Can (made seed K X) ↔
      ∃ e : GeoExpr K (.of n), Can (e.input seed) ∧ e.Fits X := by
  simp only [made, can_eSome_iff, can_eBoth_iff, can_ensureE_iff]
  exact exists_congr fun e => and_congr_right fun he => by rw [can_frames_iff hK _ _ he, and_self]

lemma can_made_of_mono (hK : ∀ x : K, Eff x) [ERep n]
    (hn : Can (finData n)) {X : Sys K n} {Y : Sys K m}
    (hy : admitsData (made seed) K Y) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Function.Injective f.mulVec) :
    Can (made seed K X) := by
  obtain ⟨_, hm, hy⟩ := hy
  obtain ⟨e, he, hfity⟩ := (can_made_iff hK).mp hy
  obtain ⟨b, rfl⟩ := isRationalPoint_matrix_iff_range.mp hf.rat
  refine (can_made_iff hK).mpr ⟨e.sub b, ?_, Y, hfity, hf, hi⟩
  simp only [input, can_eBoth_iff]
  exact ⟨hn, ⟨_,rfl⟩, he, (eff_pi_finite hm (b ·)).mpr fun i =>
    (eff_pi_finite hn (b i)).mpr fun _ => Can.of_enumerate (by eff) _⟩

lemma admits_made_closed (hK : ∀ x : K, Eff x) :
    (admitsData (made seed) K).TensorClosed := by
  apply RSys.Pred.TensorClosed.of_mono
  · have h : Can (finData Unit) := by eff
    refine ⟨inferInstance, h, (can_made_iff hK).mpr ⟨.unit, ?_, ?_⟩⟩
    · simp only [input, can_eBoth_iff]
      exact ⟨h, ⟨_,rfl⟩, can_idleE'⟩
    · rw [Fits]
  · rintro n m _ _ _ _ _ _ ⟨_,hn,hx⟩ ⟨_,hm,hy⟩
    obtain ⟨e, he, he'⟩ := (can_made_iff hK).mp hx
    obtain ⟨f, hf, hf'⟩ := (can_made_iff hK).mp hy
    have h : Can (finData (n ⊕ m)) := by eff
    refine ⟨inferInstance, h, (can_made_iff hK).mpr
      ⟨e.sum f, ?_, _, _, he', hf', rfl⟩⟩
    simp only [input, can_eBoth_iff]
    exact ⟨h, ⟨_,rfl⟩, he, hf⟩
  · rintro n m _ _ _ _ _ _ ⟨_,hn,hx⟩ ⟨_,hm,hy⟩
    obtain ⟨e, he, he'⟩ := (can_made_iff hK).mp hx
    obtain ⟨f, hf, hf'⟩ := (can_made_iff hK).mp hy
    have h : Can (finData (n × m)) := by eff
    refine ⟨inferInstance, h, (can_made_iff hK).mpr
      ⟨e.tens f, ?_, _, _, he', hf', rfl⟩⟩
    simp only [input, can_eBoth_iff]
    exact ⟨h, ⟨_,rfl⟩, he, hf⟩
  · rintro n _ _ _ ⟨_,hn,hx⟩
    obtain ⟨e, he, he'⟩ := (can_made_iff hK).mp hx
    refine ⟨inferInstance, hn, (can_made_iff hK).mpr ⟨e.dual, ?_, _, he', rfl⟩⟩
    simp only [input, can_eBoth_iff]
    exact ⟨hn, ⟨_,rfl⟩, he⟩
  · intro n m _ _ _ _ _ _ _ hy hf hi
    obtain ⟨_,hn⟩ := exists_rep_finData n
    exact ⟨inferInstance, hn, can_made_of_mono hK hn hy hf hi⟩

lemma can_made_iff_generate (hK : ∀ x : K, Eff x) [ERep n]
    (hn : Can (finData n)) {X : Sys K n} :
    Can (made seed K X) ↔ (admitsData seed K).Generate X := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨_,he,hf⟩ := (can_made_iff hK).mp hx
    exact fits_generated he hf
  · refine can_made_of_mono hK hn ?_ X.isHom_id mbij_one.1
    have le : admitsData seed K ≤ admitsData (made seed) K := by
      rintro n _ _ Y ⟨_,h,hY⟩
      refine ⟨inferInstance, h, (can_made_iff hK).mpr ⟨.leaf Y, ?_, ?_⟩⟩
      · simp only [input, can_eBoth_iff]
        exact ⟨h, ⟨_,rfl⟩, hY⟩
      · rw [Fits]
    exact RSys.Pred.generate_le le (admits_made_closed hK) _ _ _ _ hx

end OAI.NumberTheory.Transcendence.Effective

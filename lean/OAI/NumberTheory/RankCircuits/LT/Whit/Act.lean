module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Lyric
public import OAI.NumberTheory.RankCircuits.LT.Whit.Detect
public import OAI.NumberTheory.RankCircuits.LT.Finite.Within

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

namespace Singer

theorem sub (hf : Singer S ω t f) (hg : Singer S ω t g) :
    Singer S ω t (f - g) where
  continuous := hf.continuous.sub hg.continuous
  bounded := by
    obtain ⟨C, h⟩ := hf.bounded
    obtain ⟨D, k⟩ := hg.bounded
    exact ⟨_, fun _ => (norm_sub_le ..).trans (add_le_add (h _) (k _))⟩
  rational := by intros; simp only [Pi.sub_apply, hf.rational, hg.rational]
  center := by intros; rw [Pi.sub_apply, hf.center, hg.center, ← mul_sub]; rfl
  knob := by intros; rw [Amp.act_sub _ hf.continuous hg.continuous, hf.knob, hg.knob]
  sph p hp v := by rw [Amp.act_sub _ hf.continuous hg.continuous, hf.sph p hp, hg.sph p hp]
  tone p hp v := by rw [Amp.act_sub _ hf.continuous hg.continuous, hf.tone p hp, hg.tone p hp, smul_sub]
  cusp := by
    intro x
    simp only [Pi.sub_apply]
    have := hf.continuous
    have := hg.continuous
    rw [Amp.eval_sub _ (by fun_prop)
      (by fun_prop), hf.cusp, hg.cusp, sub_self]

theorem sky_bad (K : Type) [Field K] [NumberField K] (S : Set Primes) :
    Disjoint (sky K) (badPlaces K S) := by
  refine Set.disjoint_left.mpr ?_
  rintro v (h : v.row = _) ⟨_, _, e⟩
  rw [h] at e; cases e

private lemma ade_sky (v : Spot K none) (h : Knob) :
    (h.ade v).Local (sky K) :=
  ((h.loc v).within_univ.push _).mono (by
    rintro _ ⟨x, -, rfl⟩ w hw
    have : w ≠ v.place := by rintro rfl; exact hw rfl
    exact Place.readG_postG_of_ne this x)

lemma good_bad {p : Primes} (hp : p ∈ S) (v : Spot K (some p)) :
    Disjoint {v.place} (badPlaces K S) := by
  refine Set.disjoint_singleton_left.mpr ?_
  rintro ⟨q, hq, e⟩; cases e
  exact hq hp

open Amp
theorem act (hf : Singer S ω t f) {A : Amp (GL2 (Ade K))} (hA : A.Local (badPlaces K S)) :
    Singer S ω t (A.act f) where
  continuous := A.continuous_act hf.continuous
  bounded := by
    obtain ⟨C, h⟩ := hf.bounded
    obtain ⟨B, u, _, k⟩ := A.bounded
    exact ⟨_, fun x => k.le (hf.continuous.comp (by fun_prop))
      ((norm_nonneg _).trans (h 1)) (fun _ _ => h _)⟩
  rational := by simp [Amp.act, mul_assoc, hf.rational]
  center z x := by
    have := hf.continuous
    unfold Amp.act
    rw [← eval_left _ _ (by fun_prop)]
    congr 1; funext y
    rw [mul_assoc, (scalar_commute y _).eq, ← mul_assoc, hf.center]
  knob v h := by
    rw [← mul_act _ _ hf.continuous, ((ade_sky v h).commute hA (sky_bad ..)).eq,
      mul_act _ _ hf.continuous, hf.knob]
  sph p hp v := by
    rw [← mul_act _ _ hf.continuous, (v.eK_local.commute hA (good_bad hp _)).eq,
      mul_act _ _ hf.continuous, hf.sph p hp]
  tone p hp v := by
    rw [← mul_act _ _ hf.continuous, (v.T_local.commute hA (good_bad hp _)).eq,
      mul_act _ _ hf.continuous, hf.tone p hp, act_smul _ _ hf.continuous]
  cusp := by
    have := hf.continuous
    intro g
    simp only [Amp.act, mul_assoc]
    rw [swap _ _ (by fun_prop)]
    simp [hf.cusp _]

theorem smul (hf : Singer S ω t f) (c : ℂ) : Singer S ω t (c • f) := by
  simpa only [smul_act, one_act hf.continuous] using hf.act ((Local.one _).smul c)

theorem shift (hf : Singer S ω t f) {y} (hy : Rooted (badPlaces K S) y) :
    Singer S ω t (fun x => f (x*y)) := by
  rw [← funext (point_act y hf.continuous)]
  exact hf.act (.point hy)

lemma root (hf : Singer S ω t f) : LyricRoot f := hf.rational

lemma vv_upper (hf : Singer S ω t f) (x g) :
    voice f (upper x * g) = Ade.ψ x * voice f g :=
  voice_upper hf.continuous hf.root ..

lemma vv_fixed (hf : Singer S ω t f) {A : Amp (GL2 (Ade K))} (h : A.act f = f) :
    A.act (voice f) = voice f := by rw [← voice_act _ hf.continuous, h]

lemma vv_tone (hf : Singer S ω t f) (p) (hp : p ∈ S) (v) :
    (v : Spot K (some p)).T.act (voice f) = t p v • voice f := by
  rw [← voice_act _ hf.continuous, hf.tone p hp, voice_smul _ hf.continuous]

lemma vv_center (hf : Singer S ω t f) (z x) :
    voice f (x * scalar z) = ω z * voice f x := by
  rw [← voice_shift, show (fun y => f (y * scalar z)) = ω z • f from funext (hf.center z),
    voice_smul _ hf.continuous]
  rfl

lemma vv_ball (hf : Singer S ω t f) {p} (hp : p ∈ S) (v : Spot K (some p)) :
    ∀ g, ∀ k ∈ v.ballG, voice f (g * v.place.postG k) = voice f g :=
  (v.eK_act_fixed (continuous_voice hf.continuous)).mp (hf.vv_fixed (hf.sph _ hp v))

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Triple
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Noise
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas
open scoped Radio

def pour {A S : Type} [AddCommGroup A] (x : Port S A) {k : S → ℤ} (h : x.Free k)
    (c : A) : Equiv.Perm S where
  toFun i := x.put i (x.get i + k i • c)
  invFun i := x.put i (x.get i - k i • c)
  left_inv i := by simp [h i]
  right_inv i := by simp [h i]

abbrev Tank (z : Archive) := HP z.Spect (KeysPad z.E)

variable {z : Archive} (T : Torch z) (p : HPrime)

local notation "a" => traceP z.E p
local notation "P" => (p.nat:ℤˢ)
local notation "D" => (P - a + 1)

@[internal] def refill {x : Tank z} {k : Steps z} (h : hpFree x k) : Pallet z p :=
  ★[J := job z.E, y := T.y](fun w => pour x h (correction J y w))

lemma refill_joint [PlaceAPI] (hp : TestPrime z.E p) {x k} (h : hpFree x k) :
    Joint (refill T p h) := by
  standardize with hp
  intro v w e; dsimp only
  rw [(cycle hp).correction_prime e]

@[internal] def cutout (t : Spins z) (k : Steps z) : Radio z p :=
  ★[J := job z.E, y := T.y, c := T.c](fun _ _ i =>
    cameo J c y (k i) (t i))

lemma cutout_eq (t k) :
    cutout T p t k = emit p (T.flagWith k t) * (baseline p (T.flagWith k t))⁻¹ := by
  standardize; funext v σ i q
  simp only [cameo_eq,div_eq_mul_inv]
  rfl

@[internal] def playback (t : Spins z) (k : Steps z) : Radio z p :=
  ★[J := job z.E, y := T.y, c := T.c](fun v σ i =>
    song J c y (verticalAt v σ) (t i) (k i))

lemma ringing_playback (hp : TestPrime z.E p) (t k) : Ringing (playback T p t k) := by
  have y := T.y_good
  standardize with hp y
  intro v σ i q; exact song_unit y hp ..

variable {x : Tank z} {k : Steps z}
local notation "t" => hpGet x

lemma playback_eq (h : hpFree x k) :
    playback T p t k =
      twist (refill T p h) (cutout T p t (D • k)) *
      (cutout T p t 0)⁻¹ := by
  standardize with h
  funext v σ i q
  simp [song, countD, pour, h i, div_eq_mul_inv]


private lemma chip_join {E} (J : EC.Job E) (c d : Keys.Pad J) :
    Keys.chip J (Keys.join J (c+d) 0) =
      Keys.chip J (Keys.join J d 0) * Keys.chip J (Keys.join J c 0) := by
  rw [← Keys.chip_add]; congr 1
  rw [add_comm c]
  funext b; cases b <;> simp [Keys.join]

lemma refill_pad (h : hpFree x k) :
    twist (refill T p h) (emit p (T.flag (D • k)) * emit p (flashPad t)) *
        (emit p (flashPad t))⁻¹ =
      emit p (T.flag (D • k)) * sting T p k := by
  standardize with h; funext v σ i q
  simp [pour,h i,chip_join, mul_assoc, mul_inv_cancel₀ (Keys.chip_ne _ _ _)]

end Pas


namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
local notation "T" => F.torch
local notation "δ" => z.main.G.res (Q 1600)


local notation "a" => traceP z.E p
local notation "P" => (p.nat:ℤˢ)
local notation "D" => (P - a + 1)

local notation "M(" k ")" => emit p (F.torch.flag k)

private lemma ringM (_B : Boiler F K) (k) : Ringing M(k) :=
  ringing_emit (F.torch.flag_cooled K.test k)

lemma noise_merge {k l} (h : LoadsRaw k) (g : LoadsRaw l) : B.Noise (M(k) * M(l)) M(k+l) := by
  refine ⟨(B.ringM _).mul (B.ringM _), B.ringM _,?_⟩
  rw [K.play_mul T (B.ringM _) (B.ringM _),K.play_emit,K.play_emit,K.play_emit]
  exact B.slip h g

lemma noise_cut {k} (h : LoadsRaw k) (t) :
    B.Noise (cutout T p t k) (M(k) * emit p (flashPad t)) := by
  rw [cutout_eq]
  apply Noise.trim
  have r := ringing_emit ((flashPad_safe t).cooled K.test)
  refine ⟨ringing_emit ((F.torch.flagWith_safe h.tunable t).cooled K.test),
    (B.ringM _).mul r, ?_⟩
  rw [K.play_emit, K.play_mul T (B.ringM _) r, K.play_emit,K.play_emit]
  exact B.pad_mist h _

lemma noise_flash (t) :
    B.Noise (cutout T p t 0) (emit p (flashPad t)) := by
  have g := B.noise_cut .zero t
  rwa [F.torch.flag_zero,show emit p 1 * emit p (flashPad t) = _ from ?_] at g
  standardize; funext v σ; exact one_mul _


/-- Fundamental signal equivalence. -/
lemma accompany {x : Tank z} {k} (hx : hpFree x k)
    (h : LoadsRaw k) (h₁ : LoadsRaw (P • k)) (h₂ : LoadsRaw ((-a) • k)) (j) :
    B.Noise (triple T p j k) (playback T p (hpGet x) k) := by
  rw [triple_eq T K.test,playback_eq T p hx]
  have s : P • k + (-a) • k + k = D • k := by
    standardize; rw [sub_eq_add_neg,add_smul,add_smul,one_smul]
  have l : LoadsRaw (D • k) := s ▸ (h₁.add h₂).add h
  have m := ((B.noise_merge h₁ h₂).mul (.refl (B.ringM k))).trans
    (B.noise_merge (h₁.add h₂) h)
  rw [s] at m
  refine (m.mul (.refl (ringing_sting T K.test k))).trans (Noise.symm ?_)
  rw [← refill_pad T p hx]
  exact ((B.noise_cut l _).twist (refill_joint T p K.test hx)).mul (B.noise_flash _).inv

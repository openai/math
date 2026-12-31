module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Riff

/-!
# Mounting an oscillator switch

Reassemble a scanner probe at which *all* potential samples
have the required common tensor decomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh
open EN Real Riff

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {K : LabelKit} {R : RateAtlas K} {G : Geo K}
  {h : Chassis c} {m : Micro}

section
variable {l : m.Leaf} (R G h) (x : Chip)
local notation "X" => Vibe R G h m l

def voltageRiff (b : State G (h.leafLab R x m l)) : Riff G X :=
  ⟨_,b,fun v => v.voltage x⟩

def rowRiff (r : h.Row m l) : Riff G X :=
  ⟨_,0,fun v => v.rowVol x r⟩

def pilotRiff : Riff G X :=
  ⟨_,0,fun v => (v.pilotBeam x).scale (m.M^2)⟩

lemma voltage_song :
    (voltageRiff R G h (m := m) (l := l) x 0).song =
      (pilotRiff R G h x).song + ∑ r, (rowRiff R G h x r).song := by
  unfold rowRiff
  rw [sum_pi (Lab.Parts.pack _),tensPi_zero,←song_tens]
  unfold voltageRiff pilotRiff Riff.tens
  dsimp
  rw [zero_tens_zero]
  exact song_congr _ _ _ fun _ _ => rfl

end

namespace Switch

variable {I : Type} {n : I → ℕ} {S : Switch h R G m n}
  (hS : S.Good) (x : Chip)

local notation "X" => Vibe R G h m none

namespace Good

def rate (i : I) : PosReal :=
  ⟨h.rate x m none (S.r i) / (n i : ℝ),
    div_pos (h.rate ..).property (Nat.cast_pos.mpr (hS.pos _))⟩

lemma rate_mul (i : I) :
    (n i : ℝ) * hS.rate x i = h.rate x m none (S.r i) :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (hS.pos i)).ne'

def blockBeam (i) (v : X) :=
  ((v.row (S.r i)).scale (x.amp m * m.M^2)).take (hS.rate x i)

def block (i) (l : Fin (n i)) : Riff G X :=
  ⟨_, repeated ((S.chord i l).b (hS.rate x i)), hS.blockBeam x i⟩

lemma block_sum (i : I) :
    Song.mute (∑ l, (hS.block x i l).song) = (rowRiff R G h x (S.r i)).song := by
  rw [map_sum]
  let y (v : X) := (v.row (S.r i)).scale (x.amp m * m.M^2)
  change ∑ _l : Fin (n i), (Riff.rate y (hS.rate x i)).song = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ←rate_nsmul _ _ _ _ (hS.rate_mul x i)]
  apply song_congr
  intro v t
  simp [y,Vibe.rowVol,Vibe.rowBeam,RayBeam.scale,RayBeam.take,
    Chip.leafAmp,abs_mul,mul_assoc]

lemma block_norm (i) (l : Fin (n i)) :
    Song.normSq (hS.block x i l).song =
      h.wt x m none (S.r i) / m.M^2 / n i * dist (S.chord i l).b 0 ^ 2 := by
  rw [h.wt_eq,mul_div_cancel_left₀ _ (by positivity)]
  exact RateAtlas.Family.dist_sq_apply (S.chord i l).b 0 _

lemma block_beta (i : I) (v : X) (a b) :
    Rates.beta (hS.blockBeam x i v).dir
      (repeated (RateAtlas.Family.atRate a (hS.rate x i)))
      (repeated (RateAtlas.Family.atRate b (hS.rate x i))) =
    h.wt x m none (S.r i) * x.amp m / n i * Rates.beta (v.row (S.r i)).dir a b := by
  unfold blockBeam Rates.beta
  rw [RayBeam.dir_busemann_take _ a b, RayBeam.dir_busemann_scale]
  simp only [
    abs_of_pos (show 0 < x.amp m * m.M^2 by positivity),rate,h.wt_eq]
  ring

lemma block_cash (i) (l : Fin (n i)) (v : X) :
    Song.cash v (hS.block x i l).song =
      h.wt x m none (S.r i) * x.amp m / n i *
        Rates.beta (v.row (S.r i)).dir 0 (S.chord i l).b :=
  hS.block_beta x i v 0 _

variable [Fintype I] (S)

open Classical

def rest : Song G X :=
  (pilotRiff R G h x).song +
  ∑ i : ↥((Set.range S.axis)ᶜ), (rowRiff R G h x (osc h i)).song

lemma scanner_sum {M : Type*} [AddCommMonoid M] (f : h.Row m none → M) :
    ∑ r, f r = (∑ i : ↥((Set.range S.axis)ᶜ), f (osc h i)) +
      (f (.inr none) + ∑ j, f (.inl j)) + ∑ i, f (S.r i) := by
  let T := ↥((Set.range S.axis)ᶜ)
  let e : I ⊕ T ≃ c.Osc := (Equiv.sumCongr
      (Equiv.ofInjective _ S.axis.injective) (Equiv.refl T)).trans
        (Equiv.sumCompl (· ∈ Set.range S.axis))
  have eq : ∑ i, f (osc h i) = (∑ i, f (S.r i)) + ∑ i : T, f (osc h i) := by
    rw [←Equiv.sum_comp e,Fintype.sum_sum_type]
    rfl
  rw [Fintype.sum_sum_type, Fintype.sum_option,eq]
  exact (show ∀ a b c d : M, a + (b + (c + d)) = d + (b + a) + c by intros; ac_rfl) _ _ _ _

variable {S}

def total : Song G X :=
  (rest S x + (rowRiff R G h (m := m) (l := none) x (.inr none)).song +
    ∑ j, (rowRiff R G h (m := m) (l := none) x (.inl j)).song) +
  ∑ i, ∑ l, (hS.block x i l).song

lemma total_mute :
    Song.mute (hS.total x) = (voltageRiff R G h x 0).song := by
  unfold total rest
  rw [voltage_song,scanner_sum S]
  have hr r : Song.mute (rowRiff R G h (l := none) (m := m) x r).song =
      (rowRiff R G h x r).song := rfl
  rw [map_add,map_sum]
  simp_rw [block_sum]
  simp only [map_add,map_sum,hr,add_assoc]
  rfl

lemma mounted {b} (hb : (voltageRiff R G h x b).song = hS.total x) :
    S.Mount x b := by
  constructor
  · change Song.normSq (voltageRiff R G h x b).song = _
    rw [hb,total,map_add,map_sum]
    simp_rw [map_sum,block_norm]
    simp [rest,rowRiff,pilotRiff,normSq_song]
  · intro v
    change Song.cash v (voltageRiff R G h x b).song = _
    rw [hb,total,map_add,map_sum]
    simp_rw [map_sum,block_cash]
    simp [rest,rowRiff,pilotRiff,cash_song]

lemma mount :
    ∃ b, S.Mount x b ∧ (voltageRiff R G h x b).song = hS.total x := by
  obtain ⟨b,hb⟩ := exists_probe _ _ (hS.total_mute x)
  exact ⟨b,hS.mounted x hb.symm,hb.symm⟩

end Good
namespace Good

def test (i) (l : Fin (n i)) : Chord (State G (hS.block x i l).lab) where
  b := (hS.block x i l).b
  plus := repeated ((S.chord i l).plus (hS.rate x i))
  minus := repeated ((S.chord i l).minus (hS.rate x i))
  offset := (S.chord i l).offset

lemma test_d (i) (l : Fin (n i)) :
    (hS.test x i l).d = √(hS.rate x i) * (S.chord i l).d := by
  unfold Chord.d
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),mul_pow,sq_sqrt (hS.rate x i).property.le]
  exact RateAtlas.Family.dist_sq_apply ..

lemma test_good (i) (l : Fin (n i)) : (hS.test x i l).Good := by
  constructor
  · have e := congrArg (fun a => RateAtlas.Family.atRate a (hS.rate x i))
      (hS.chord i l).mid
    rw [RateAtlas.Family.interp_apply _ _ _ _ (by norm_num) (by norm_num)] at e
    exact e
  · rw [test_d]
    exact mul_pos (sqrt_pos.mpr (hS.rate x i).property) (hS.chord i l).pos

lemma amp_rel (i : I) :
    √(hS.rate x i) * S.amp x i =
      h.wt x m none (S.r i) * x.amp m / n i := by
  unfold amp
  rw [h.wt_eq,mul_div_assoc,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  change √(hS.rate x i) * (_ * (_ * √(hS.rate x i))) = _
  rw [mul_left_comm, mul_left_comm √(hS.rate x i), mul_self_sqrt (hS.rate x i).property.le]
  simp [rate]
  ring

lemma test_fit (i) (l : Fin (n i)) (u : ℝ) (k : Index n) (v : X)
    (hf : S.Fit x u k v) :
    (if l.val < (k i).val then Chord.Pos else Chord.Neg)
      (hS.test x i l) u 1 ((hS.block x i l).beam v).dir := by
  have key (z c) (hh : (S.chord i l).d * z ≤
      S.amp x i * Rates.beta (v.row (S.r i)).dir (S.chord i l).b c) :
      (hS.test x i l).d * z ≤
        1 * Rates.beta (hS.blockBeam x i v).dir
          (repeated ((S.chord i l).b (hS.rate x i))) (repeated (c (hS.rate x i))) := by
    rw [one_mul, test_d, hS.block_beta x i v _ c, ←amp_rel hS,
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
  split
  · next h => exact key _ (S.chord i l).plus (hf.pos i l h)
  · next h => exact key _ (S.chord i l).minus (hf.neg i l (not_lt.mp h))

end Good
end Switch
end OAI.NumberTheory.Langlands.LatticeModifications.Mesh

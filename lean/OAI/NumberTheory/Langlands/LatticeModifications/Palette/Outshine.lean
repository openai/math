module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Spray
import OAI.NumberTheory.Langlands.GaussianPair.Chernoff
import OAI.NumberTheory.Langlands.Union

@[expose] public section

noncomputable section

/-!
# Sharing all detector scratch registers

Extend detector and total by one larger scratch. Thus at residue
we can argue entirely in this larger tensor product.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open Langlands

open _root_.Filter _root_.Topology Langlands.EN Mesh

variable {K : LabelKit} {G : Geo K} {X : Type}
  {d u : Riff G X} {i : X} {s : Set X} {k : ℝ} {m : Micro}

def Beacon (d : Riff G X) (i : X) (s : Set X) (k : ℝ) : Prop :=
  s.Nonempty → ∃ c : State G d.lab, 0 < dist c 0 ∧
    ∀ j ∈ s, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (interp 0 c t) ((d.beam j).point t) ^ 2 +
        2 * t^2 * dist c 0 * k ≤
      dist (interp 0 c t) ((d.beam i).point t) ^ 2

private def spare (A : Lab K) : Riff G X :=
  ⟨A, 0, fun _ => 0⟩

private theorem carry (h : Beacon d i s k)
    (f : State G d.lab → State G u.lab)
    (hf : Isometry f) (hz : f 0 = 0)
    (hp : ∀ j t, f ((d.beam j).point t) = (u.beam j).point t) :
    Beacon u i s k := by
  intro hs
  obtain ⟨c,hc,he⟩ := h hs
  refine ⟨f c, by rwa [← hz, hf.dist_eq], fun j hj => ?_⟩
  rw [← hz]
  simpa only [← hp, ← hf.interp, hf.dist_eq] using he j hj

private theorem extend (h : Beacon d i s k) (A : Lab K)
    (hu : d.song + (spare A).song = u.song) : Beacon u i s k := by
  have h' : Beacon (d.tens (spare A)) i s k := by
    refine carry h (fun x => x ⊗ₑ 0) (Isometry.of_dist_eq fun x y => ?_)
      (zero_tens_zero ..) (fun _ _ => rfl)
    change dist (x ⊗ₑ (0 : State G A)) (y ⊗ₑ 0) = _
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [dist_tens_sq]; simp)
  rw [← Riff.song_tens, Riff.song_eq] at hu
  obtain ⟨g,-,hp⟩ := hu
  exact carry h' (push g) (Isometry.of_dist_eq fun _ _ => dist_push ..) (push_zero ..) hp

private theorem deters :
    d.deters m i s ↔ ∃ A, Beacon (d.tens (spare A)) i s (m.M ^ (0.001 : ℝ)) := by
  constructor
  · intro h
    by_cases hs : s.Nonempty
    · obtain ⟨A,hA⟩ := h hs
      exact ⟨A, fun _ => hA⟩
    · exact ⟨K.unit, fun h => (hs h).elim⟩
  · rintro ⟨A,hA⟩ hs
    exact ⟨A, hA hs⟩

private theorem spare_pair (A B : Lab K) :
    (spare A : Riff G X).song + (spare B).song = (spare (A.prod B)).song := by
  rw [← Riff.song_tens, Riff.song_eq]
  refine ⟨Lab.Gate.refl _, ?_, fun _ _ => ?_⟩ <;>
    exact (push_refl _).trans (zero_tens_zero G A B)

private theorem green (sets : X → Set X) (h : ∀ i, d.deters m i (sets i)) (J : Finset X) :
    ∃ A, ∀ i ∈ J, Beacon (d.tens (spare A)) i (sets i) (m.M ^ (0.001 : ℝ)) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨K.unit, by simp⟩
  | @insert i J _ ih =>
    obtain ⟨A,hA⟩ := deters.mp (h i)
    obtain ⟨B,hB⟩ := ih
    refine ⟨A.prod B, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply extend hA B
      rw [Riff.song_tens, Riff.song_tens, add_assoc, spare_pair]
    · apply extend (hB j hj) A
      rw [Riff.song_tens, Riff.song_tens, add_right_comm, add_assoc, spare_pair]

private theorem lift (W : Wand G X) (u : Riff G X) (A : Lab K) (t : ℝ) :
    rk (⨆ i, ((W.p (u.tens (spare A))).light i).ge t) ≤
      rk (⨆ i, ((W.p u).light i).ge t) := by
  obtain ⟨P,hP⟩ := W.mix u (spare A) (u.tens (spare A)) rfl
  have zero i : (W.p (spare A)).light i = 0 :=
    dist_eq_zero.mp (sq_eq_zero_iff.mp ((W.p (spare A)).variance i))
  rw [← one_mul (rk (⨆ i, ((W.p u).light i).ge t)), ← (W.p (spare A)).mass,
      ← P.leftHom_scale, ← P.leftHom.rk_apply]
  apply rk_mono
  refine iSup_le fun i => ?_
  rw [← hP, zero, P.tensor2_zero]
  exact P.leftHom.monotone (le_iSup (fun i => ((W.p u).light i).ge t) i)

variable {I : Type} [Fintype I] {n : I → ℕ} {g : ℕ} {L : Strip n g X} {P : Rig n g G X}
  {a : ℝ}

def Beacons (P : Rig n g G X) (L : Strip n g X) (m : Micro) : Prop :=
  ∀ i, Beacon P.detector i {j | L.tile i ≠ L.tile j} (m.M ^ (0.001 : ℝ))

theorem backdrop [Fintype X] (W : Wand G X) (h : Panorama P u L m a) :
    ∃ P' u', Panorama P' u' L m a ∧ Beacons P' L m ∧
      ∀ t, rk (⨆ i, ((W.p u').light i).ge t) ≤ rk (⨆ i, ((W.p u).light i).ge t) := by
  obtain ⟨A,hA⟩ := green _ h.deter Finset.univ
  refine ⟨{ P with detector := P.detector.tens (spare A) }, u.tens (spare A),
    ?_, (fun i => hA i (Finset.mem_univ i)), lift W u A⟩
  refine ⟨?_, ?_, h.small, h.switch, h.smooth_b, h.smooth_var, h.smooth, ?_, ?_, ?_⟩
  · dsimp only
    rw [Riff.song_tens, Riff.song_tens, h.total]; abel
  · intro i
    change (u.beam i).variance + 0 = _
    rw [add_zero, h.variance]
  · change P.detector.b ⊗ₑ (0 : State G A) = 0
    rw [h.detector_b, zero_tens_zero]
  · intro i j
    exact congrArg (· + (0:ℝ)) (h.detector_var i j)
  · intro i
    exact deters.mpr ⟨K.unit, extend (hA i (Finset.mem_univ i)) K.unit rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

/-!
# Separating tiles

Beacon: a score Z on detector with covariance jump k between target
and rivals. Tilt via Chernoff; at threshold v+s (v=peak²), one Z cut
splits targets without disturbing the grading on non-detector.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open _root_.Filter Real EN Mesh
open scoped _root_.Topology

def tiny (k v s : ℝ) := exp (-v/2 - s - k/4)

theorem Near.gap_add {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {x y : Score2 L} {k v e b : ℝ} (h : Near v e x y) (s : ℝ)
    (hk : 4 ≤ k) (hb : 1 ≤ k*b) (he : e*k^4 ≤ 1) :
    gap (y.ge (v+s+b)) (x.ge (v+s)) ≤ tiny k v s := by
  have kp : 0 < k := by linarith
  have bp := pos_of_mul_pos_right (zero_lt_one.trans_le hb) kp.le
  obtain ⟨c,hc,hp⟩ := h
  refine (hp.chernoff_gap _ _ (show 0 ≤ 1 + k^2 by positivity)
    (neg_nonpos.mpr (sq_nonneg k))).trans (exp_le_exp.mpr ?_)
  have ek : (v-c)*k^4 ≤ 1 := le_trans (by gcongr) he
  have ek' : (v-c)*k^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos kp)
    linarith only [ek, show 1 ≤ k^2 from one_le_pow₀ (by linarith)]
  linarith only [ek,ek',bp,mul_le_mul_of_nonneg_left hb kp.le,hk]

variable {K : LabelKit} {G : Geo K} {X : Type} {det : Riff G X}

private theorem test (D : Plate det) {i J k} (h : Beacon det i J k) (hJ : J.Nonempty)
    (hb : det.b = 0) (hv : ∀ j, (det.beam j).variance = (det.beam i).variance) :
    ∃ (Z : Score2 D.L) (c : X → ℝ),
      (∀ j, GaussianPair ((D.light j).pairLaw Z) (det.beam j).variance 1 (c j)) ∧
      ∀ j ∈ J, c i + k ≤ c j := by
  obtain ⟨x,hx,hd⟩ := h hJ
  let Y := D.c.log x
  let Z := dilate (dist x 0)⁻¹ Y
  have hm := D.c.dilate_mem (D.c.log_mem x) (inv_nonneg.mpr hx.le)
  have hn : dist Z 0 = 1 := by
    rw [dist_dilate_zero _ (inv_nonneg.mpr hx.le), D.c.dist_log, hb, inv_mul_cancel₀ hx.ne']
  refine ⟨Z, fun j => pairing (D.light j) Z, fun j => ?_, fun j hj => ?_⟩
  · have hp := D.c.pair (D.light_mem j) hm
    rwa [hn, one_pow, D.variance] at hp
  have hlim : dist Y (D.light j)^2 + 2 * dist x 0 * k ≤ dist Y (D.light i)^2 := by
    apply le_of_tendsto_of_tendsto (((D.log_lim hb x j).pow 2).add_const _)
      ((D.log_lim hb x i).pow 2)
    filter_upwards [hd j hj, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    field_simp
    linarith only [ht]
  dsimp only [Z]
  simp only [pairing_dilate_right _ _ (inv_nonneg.mpr hx.le)]
  rw [← le_sub_iff_add_le', ← mul_sub, ← div_eq_inv_mul, le_div_iff₀ hx,
    pairing_comm _ Y, pairing_comm (D.light i) Y, pairing, pairing, D.variance,
    D.variance, hv j]
  linarith only [hlim]

private theorem zero (D : Plate det) (i) :
    GaussianPair ((D.light i).pairLaw (0 : Score2 D.L)) (det.beam i).variance 0 0 := by
  have h := D.c.pair (D.light_mem i) (D.c.log_mem det.b)
  simpa [D.c.center, D.variance] using h

theorem outshine [Fintype X] (W : Wand G X)
    {r u : Riff G X} {k v : ℝ} (s : ℝ)
    (P : IndepPair (W.p det).L (W.p r).L (W.p u).L)
    (hP : ∀ j, P.tensor2 ((W.p det).light j) ((W.p r).light j) = (W.p u).light j)
    (hvar : ∀ j, (det.beam j).variance + (r.beam j).variance = v)
    (grade : Score (W.p r).L)
    {i J} (h : Beacon det i J k) (hk : 2 ≤ k)
    (hb : det.b = 0) (hv : ∀ j, (det.beam j).variance = (det.beam i).variance) :
    Tint (P.rightHom.mapScore grade)
      (⨆ j ∈ J, ((W.p u).light j).ge (v+s)) (((W.p u).light i).ge (v+s))
      ((Fintype.card X + 1) * tiny k v s) := by
  classical
  have ht : 0 ≤ tiny k v s := (exp_pos _).le
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot]
    exact Tint.bot (by positivity)
  obtain ⟨Z,c,hc,hjump⟩ := test (W.p det) h hJ hb hv
  let T := P.leftHom.mapScore Z
  have law j : GaussianPair (((W.p u).light j).pairLaw T) v 1 (c j) := by
    have hp := pair_tensor P (hc j) (zero (W.p r) j)
    rw [hvar, hP, add_zero, add_zero, P.tensor2_zero] at hp
    exact hp
  let threshold := c i + k/2
  let d := T.ge threshold
  let cuts j := ((W.p u).light j).ge (v+s)
  apply Tint.of_detect (D := d)
  · rw [← hP]
    exact splits_detector P grade Z ((W.p det).light i) ((W.p r).light i) _ _
  rw [add_mul, one_mul]
  apply add_le_add
  · have cost (j : J) : gap (cuts j) d ≤ tiny k v s := by
      refine ((law j).chernoff_gap _ threshold zero_le_one (neg_nonpos.mpr zero_le_one)).trans
        (exp_le_exp.mpr ?_)
      unfold threshold
      linarith only [hjump _ j.2,hk]
    have : Nonempty J := hJ.to_subtype
    calc
      _ = gap (⨆ j : J, cuts j) (⨆ _ : J, d) := by rw [iSup_subtype, iSup_const]
      _ ≤ ∑ j : J, tiny k v s := (gap_iSup _ _).trans (Finset.sum_le_sum fun j _ => cost j)
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) ht
  · rw [inf_comm]
    refine ((law i).chernoff_inf _ threshold zero_le_one zero_le_one).trans (exp_le_exp.mpr ?_)
    unfold threshold
    linarith only [hk]

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

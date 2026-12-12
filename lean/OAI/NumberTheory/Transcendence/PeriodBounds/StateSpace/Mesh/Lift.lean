/- See also StateSpace.Step.Motion.Window (widening); `tile_tracks` below
takes inspiration / a few lines too from that extraction.
Project credits apply. -/

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.LabelChart

/-!
# Lifting a grid permutation

Prepend and append an untouched digit in each wire. New model: radix tiles
(first-digit vectors), run old model inside each tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Set Metric

variable [Digit] {ι : Type}

namespace Cube

local notation "b" => (Digit.val : ℝ)

lemma bp : 0 < b := by exact_mod_cast Digit.prime.pos

/-! ### Taking the first digit in the cube -/

def slotOK (k : ℤ) := k ∈ Set.Ico 0 (Digit.val : ℤ)

lemma slot_ok {x : ℝ} (hx : x ∈ Ico 0 1) : slotOK ⌊b*x⌋ :=
  ⟨Int.floor_nonneg.mpr (mul_nonneg bp.le hx.1),Int.floor_lt.mpr (by
    push_cast
    exact mul_lt_of_lt_one_right bp hx.2)⟩

lemma unslot {x : ℝ} (k : ℤ) (hx : x ∈ Ico 0 1) :
    ⌊b * (b⁻¹ * (x + k))⌋ = k := by
  rw [mul_inv_cancel_left₀ bp.ne',Int.floor_add_intCast,Int.floor_eq_zero_iff.mpr hx,zero_add]

lemma paste_mem {k : ℤ} (hk : slotOK k) {x : ℝ} (hx : x ∈ Ico 0 1) :
    b⁻¹ * (x + k) ∈ Ico 0 1 :=
  ⟨mul_nonneg (inv_nonneg.mpr bp.le) (add_nonneg hx.1 (by exact_mod_cast hk.1)),
   (inv_mul_lt_iff₀ bp).mpr (by
     rw [mul_one]
     apply (add_lt_add_left hx.2 _).trans_le
     have := hk.2
     exact_mod_cast (by omega : 1 + k ≤ Digit.val))⟩

def key (x : ι → ℝ) := fun i => ⌊b * x i⌋

def coords (k : ι → ℤ) : ι → ℝ := fun i => k i

def center (x : ι → ℝ) := b • x - coords (key x)

lemma center_mem (x : ι → ℝ) : center x ∈ half ι :=
  fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

def nest (k : ι → ℤ) (x : ι → ℝ) := b⁻¹ • (x + coords k)

lemma key_nest {x : ι → ℝ} (k : ι → ℤ) (hx : x ∈ half ι) :
    key (nest k x) = k := funext fun i => unslot _ (hx i)

lemma center_nest {x : ι → ℝ} (k : ι → ℤ) (hx : x ∈ half ι) :
    center (nest k x) = x := by
  rw [center,key_nest k hx,nest,smul_inv_smul₀ bp.ne',add_sub_cancel_right]

lemma nest_center (x : ι → ℝ) : nest (key x) (center x) = x := by
  rw [nest,center,sub_add_cancel,inv_smul_smul₀ bp.ne']

lemma dist_nest (k : ι → ℤ) (x y : ι → ℝ) [Fintype ι] :
    dist (nest k x) (nest k y) = b⁻¹ * dist x y := by
  rw [nest,nest,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bp),dist_add_right]

def zoom : (ι → ℝ) →ₗ[ℝ] ι → ℝ := b • LinearMap.id

lemma zoom_onto : Function.Surjective (zoom (ι := ι)) :=
  fun x => ⟨b⁻¹ • x,smul_inv_smul₀ bp.ne' _⟩

def tile (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :=
  nest (key x) (f (center x))

variable [Fintype ι] {x y : ι → ℝ}

def bars (ι : Type) [Fintype ι] :=
  pull (levels ι b) zoom_onto 0

lemma key_eq (hx : x ∈ half ι) (hy : y ∈ half ι)
    (h : SamePiece (bars ι) x y) : key x = key y := by
  have h' : SamePiece (levels ι b) (b • x) (b • y) := by simpa [zoom] using h.pull
  have bound {z : ι → ℝ} (hz : z ∈ half ι) (i) : |(b • z) i| ≤ b := by
    change |b * z i| ≤ _
    rw [abs_mul,abs_of_pos bp]
    exact mul_le_of_le_one_right bp.le (abs_half hz i)
  exact funext fun i => h'.floor_eq (bound hx i) (bound hy i)

section Tiling
open scoped Classical

def keys (ι : Type) [Fintype ι] : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico 0 (Digit.val : ℤ)

lemma key_mem (hx : x ∈ half ι) : key x ∈ keys ι :=
  Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr (slot_ok (hx i))

def tiles (s : Finset (Wall ι)) : Finset (Wall ι) :=
  bars ι ∪ (keys ι).biUnion fun k => pull (frame s) zoom_onto (-coords k)

variable {s : Finset (Wall ι)}

lemma sub_tiles (hx : x ∈ half ι) :
    pull (frame s) zoom_onto (-coords (key x)) ⊆ tiles s :=
  fun _ hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,key_mem hx,hw⟩)

lemma off_tiles (hx : x ∈ off (tiles s)) : center x ∈ off s := by
  refine off_of_frame (center_mem _) ?_ .refl
  intro w hw
  rw [center,sub_eq_add_neg]
  exact pull_ne (off_anti (sub_tiles (off_half hx)) hx) hw

lemma tile_model {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
    (hf : Model s g f) : Model (tiles s) g (tile f) where
  maps x hx i := paste_mem (slot_ok (off_half hx i)) (hf.maps _ (off_tiles hx) i)
  inj := by
    rintro x hx y hy e
    unfold tile at e
    have fx := hf.maps _ (off_tiles hx)
    have fy := hf.maps _ (off_tiles hy)
    have ek := congrArg key e
    rw [key_nest _ fx,key_nest _ fy] at ek
    have ec := congrArg center e
    rw [center_nest _ fx,center_nest _ fy] at ec
    exact (nest_center x).symm.trans ((congrArg₂ nest ek
      (hf.inj (off_tiles hx) (off_tiles hy) ec)).trans (nest_center y))
  affine x hx y hy h := by
    have ek := key_eq (off_half hx) (off_half hy)
      (h.mono (show bars ι ⊆ tiles s from Finset.subset_union_left))
    have same : SamePiece s (center x) (center y) := by
      rw [center,center,← ek, sub_eq_add_neg, sub_eq_add_neg]
      exact ((h.mono (sub_tiles (off_half hx))).pull).mono subset_frame
    rw [tile,tile,ek,nest,nest,← smul_sub,add_sub_add_right_eq_sub,
      hf.affine _ (off_tiles hx) _ (off_tiles hy) same,center,center,ek,
      sub_sub_sub_cancel_right,← smul_sub,Matrix.mulVec_smul,inv_smul_smul₀ bp.ne']

def tileK (ι : Type) [Fintype ι] (K : ℝ) :=
  (bars ι).card + (keys ι).card * (K + 2 * (Fintype.card ι : ℝ))

lemma tile_card {K : ℝ} (h : (s.card : ℝ) ≤ K) :
    ((tiles s).card : ℝ) ≤ tileK ι K := by
  have : (tiles s).card ≤ (bars ι).card + (keys ι).card * (s.card + 2 * Fintype.card ι) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left
      (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => card_pull.trans card_frame)) _)
  apply (Nat.cast_le (α := ℝ)).mpr this |>.trans
  push_cast
  unfold tileK
  gcongr

end Tiling

/-! ### Fine grid laid over the old one -/

variable {n : ℕ}
open LabelChart

abbrev UpperBit (ι : Type) (n : ℕ) :=
  Labels ((radial (ι := ι) (n+1)).high (radial n).hi)

abbrev LowerBit (ι : Type) (n : ℕ) :=
  Labels ((radial (ι := ι) (n+1)).low (radial n).lo)

def above (z : UpperBit ι n) : ι → ℤ :=
  fun i => (z i).val

def dust (w : LowerBit ι n) := (b^n)⁻¹ • w.xy

lemma dust_small (w : LowerBit ι n) : ‖dust w‖ ≤ mesh n := by
  rw [dust,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos bp n)),
    mesh,two_mul,pow_add,mul_inv]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
    (inv_pos.mpr (pow_pos bp n)).le).mpr fun i => ?_) ((inv_pos.mpr (pow_pos bp n)).le)
  rw [Labels.xy_apply,Real.norm_eq_abs,abs_of_nonneg (Word.xy_nonneg _)]
  have h := Word.xy_lt (w i)
  have : (((radial (ι := ι) (n+1)).low (radial n).lo) i).hi = -(n:ℤ) := by
    simp [DigitBand.lo]; omega
  rw [this,tick_neg,tick_nat] at h
  exact h.le

omit [Fintype ι] in
lemma enclose_site (h : radial (ι := ι) n ≤ radial (n+1))
    (w : LowerBit ι n) (x : box ι n) (z : UpperBit ι n) :
    (show box ι (n+1) from enclose h (w,x,z)).site =
      nest (above z) (x.site + dust w) := by
  have wall : z.xy = (b^n) • coords (above z) := by
    funext i
    have : (((radial (ι := ι) (n+1)).high (radial n).hi) i).lo = n := by
      simp [DigitBand.hi]; omega
    simp only [Labels.xy_apply,Word.xy,this,tick_nat,Pi.smul_apply,smul_eq_mul,coords,above,
      Int.cast_natCast]
  apply smul_right_injective _ (pow_pos bp (n+1)).ne'
  dsimp only
  rw [← xy_eq,enclose_xy]
  dsimp only
  rw [xy_eq x,wall,nest,pow_succ,mul_smul,smul_inv_smul₀ bp.ne',smul_add,smul_add,dust,
    smul_inv_smul₀ (pow_pos bp n).ne']
  abel

/-! ### Tracking -/

def bill (ι : Type) [Fintype ι] (K : ℝ) (m : ℕ) :=
  tarnish ι K (m-1) + brim ι K 1 (m-1)

lemma bill_decay (ι : Type) [Fintype ι] (K : ℝ) : Bond.Decays (bill ι K) :=
  ((tarnish_decay ι K).add (brim_decay ι K 1)).along zero_lt_one 1 fun n => by
    rw [one_mul]; exact_mod_cast (by omega : n ≤ n-1+1)

lemma tile_tracks (K : ℝ) :
    ∃ M : ℝ, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g s f},
      Tracks K s g f p →
      Tracks M (tiles s) g (tile f) (relay (radial_mono (show n ≤ n+1 from n.le_succ)) p) := by
  obtain ⟨M,hM⟩ := (certify (ι := ι) (tileK ι K) (b * (1 + K + warpK ι K))
    (bill_decay ι K)).exists
  refine ⟨M,?_⟩
  intro n p g s f hp
  refine hM (tile_model hp.toModel) (tile_card hp.walls) ?_
  have h : radial (ι := ι) n ≤ radial (n+1) := radial_mono (Nat.le_succ n)
  have m := hp.landing.and (brim_most hp.walls 1)
  rw [bill,Nat.add_sub_cancel]
  refine (m.fst.snd.equiv (enclose h).symm).mono fun u hu _ => ?_
  obtain ⟨⟨w,x,z⟩,rfl⟩ := (enclose h).surjective u
  rw [Equiv.symm_apply_apply] at hu
  dsimp only at hu
  obtain ⟨⟨_,good⟩,ball⟩ := hu
  rw [abs_one,one_mul] at ball
  have dw (a : ι → ℝ) : dist (a + dust w) a ≤ mesh n := by simpa using dust_small w
  have dx := dw (box.site x)
  have hx := off_half (ball (mem_closedBall.mpr dx))
  rw [relay_apply,enclose_site,enclose_site,tile,key_nest _ hx,center_nest _ hx,dist_nest]
  have bd := hp.toModel.dist_le hp.walls ball ((dist_comm ..).trans_le dx)
  calc
    _ ≤ b⁻¹ * ((mesh n + K * mesh n) + warpK ι K * mesh n) :=
      mul_le_mul_of_nonneg_left
        ((dist_triangle ..).trans <| add_le_add
          ((dist_triangle ..).trans (add_le_add (dw _) good)) bd)
        (inv_pos.mpr bp).le
    _ = _ := by
      rw [mesh,mesh,Nat.mul_add,pow_add]
      have := bp
      field_simp
      ring

lemma ilift (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 → Implements K g p →
      ∃ q : Equiv.Perm (box ι (n+1)), Implements L g q ∧
        ∀ {A : Arena} (t : Therm) (h : radial (ι := ι) n ≤ radial (n+1)) (x : A (box ι n)),
          run q (DigitBand.grow t h x) = DigitBand.grow t h (run p x) := by
  obtain ⟨M,hc⟩ := tile_tracks (ι := ι) K
  obtain ⟨L,hi⟩ := (implement ι M).exists
  refine ⟨L,?_⟩
  rintro n p g hg ⟨_,_,s,f,hp⟩
  exact ⟨_, hi hg (hc hp), fun t h x => run_relay t h p x⟩

end Cube
end OAI.NumberTheory.Transcendence.PeriodBounds

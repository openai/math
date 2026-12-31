module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MLBasic

/-!
# Resolving a displacement by period mismatch

A period near a large coordinate vector sees separation: that period
is moved by the frame through many blur widths. If it's moved too far
for direct comparison to the spacing of the competitor lattice,
we can instead use a period near a suitable fraction of it.
The basis bounds for both lattices are independent of the microscope,
thanks to transporting the bounds of the target at short duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
open Traj Period Compression Matrix Real
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Λ : Period ι} {B : ℝ}

private lemma approximate (h : Λ.Thick B) (x : V ι) :
    ∃ y, (y,()) ∈ Λ.ml ∧ ‖y-x‖ ≤ B := by
  obtain ⟨g,hg,h1,_⟩ := h
  obtain ⟨x,rfl⟩ := (lin g).surjective x
  let z : V ι := fun i => ⌊x i⌋
  have hz := (hg z).mpr (fun _ => ⟨_,rfl⟩)
  obtain ⟨_,hy⟩ := ML.mem_proj.mp hz
  refine ⟨_,hy,?_⟩
  rw [← map_sub]
  refine (linfty_opNorm_mulVec ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h1)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  change -1 ≤ ⌊x i⌋ - x i ∧ (⌊x i⌋ : ℝ) - x i ≤ 1
  constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]

private lemma spacing (h : Λ.Thick B) {x y} (hx : (x,()) ∈ Λ.ml) (hy : (y,()) ∈ Λ.ml)
    (hlt : B * ‖x-y‖ < 1) : x = y := by
  obtain ⟨g,hg,_,hg'⟩ := h
  let z := lin g⁻¹ (x-y)
  have hz : lin g z = x-y := lin_apply_inv g _
  have hm := (hg z).mp (hz.symm ▸ ML.fst_mem_proj (Λ.ml.sub_mem hx hy) :
    lin g z ∈ Λ.ml.proj)
  have hz0 : z = 0 := by
    funext i
    obtain ⟨n,hn⟩ := hm i
    have lt : ‖z i‖ < 1 := (norm_le_pi_norm z i).trans_lt
      ((linfty_opNorm_mulVec ..).trans_lt
        ((mul_le_mul_of_nonneg_right hg' (norm_nonneg _)).trans_lt hlt))
    rw [Real.norm_eq_abs, ← hn] at lt
    have : |n| < 1 := by exact_mod_cast lt
    have e : n = 0 := by rw [abs_lt] at this; omega
    rw [← hn,e,Int.cast_zero,Pi.zero_apply]
  rw [hz0,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- A fixed volume ratio bound. -/
def Volumes (ι : Type) [Fintype ι] [DecidableEq ι] (B D : ℝ) : Prop :=
  ∀ Λ Λ' : Period ι, Λ.Thick B → Λ'.Thick (2*B) → Λ.ml.vol ≤ D * Λ'.ml.vol

private lemma det_lin (g : GL ι ℝ) : ((lin g).det : ℝ) = g.val.det :=
  (LinearEquiv.coe_det _).trans (LinearMap.det_toLin' _)

theorem volumes (ι : Type) [Fintype ι] [DecidableEq ι] {B : ℝ} (hb : 0 < B) :
    ∃ D, Volumes ι B D := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Matrix ι ι ℝ) (2*B)).exists_bound_of_continuousOn
    continuous_id.matrix_det.continuousOn
  have bound (g : GL ι ℝ) (hg : ‖g.val‖ ≤ 2*B) : |((lin g).det : ℝ)| ≤ C := by
    rw [det_lin]
    exact hC _ (by simpa using hg)
  refine ⟨C*C,fun Λ Λ' h h' => ?_⟩
  obtain ⟨g,hg,g1,_⟩ := h
  obtain ⟨k,hk,_,k2⟩ := h'
  rw [hg.vol,hk.vol]
  simp only [Nat.card_unique, Nat.cast_one,one_mul]
  have e := bound _ (g1.trans (by linarith))
  have f := bound _ k2
  rw [← lin_symm,LinearEquiv.det_symm,map_inv, Units.val_inv_eq_inv_val, abs_inv] at f
  rw [mul_assoc]
  exact e.trans (le_mul_of_one_le_right ((abs_nonneg _).trans e)
    ((inv_le_iff_one_le_mul₀ (abs_pos.mpr (Units.ne_zero _))).mp f))

/-- Sufficient fixed smallness tolerance for lattice recognition. -/
def toll (B : ℝ) := min (1/2) (1/(8*B*B))

lemma toll_pos (hb : 0 < B) : 0 < toll B := by unfold toll; positivity

structure Range (m : Micro) (s k B : ℝ) : Prop where
  pos : 0 < B
  room : 4 * m.lg * B ≤ k
  tall : 2 * B ≤ k
  gap : 400 * m.detBlur * s ≤ k * sep m
  spacing : 2*B * (200*m.detBlur + 2*toll B*B) < 1

variable {p : Nat.Primes} {E : Env p ι} {d : ℕ} {dst src : Fin d → ι}
  {m : Micro} {s k D : ℝ} {A : GL ι ℝ} {z : Fin d → ℝ}

lemma Range.k_pos (h : Range m s k B) : 0 < k :=
  (mul_pos (by norm_num) h.pos).trans_le h.tall

private lemma entry_low (hs : 0 < s)
    (hf : Dial m (toll B) dst src s z A) (j) (hj : |z j| = ‖z‖) :
    ‖z‖ / 2 ≤ s * |(A.val - 1) (dst j) (src j)| := by
  have h := (abs_abs_sub_abs_le_abs_sub ..).trans ((hf.entry j).trans
    (mul_le_mul_of_nonneg_right (min_le_left (1/2) _) (norm_nonneg _)))
  rw [abs_mul,abs_of_pos hs,hj] at h
  linarith [(abs_le.mp h).1]

private lemma shift_low (R : Range m s k B) (hs : 0 < s)
    (hf : Dial m (toll B) dst src s z A) (hz : sep m ≤ ‖z‖)
    (j) (hj : |z j| = ‖z‖)
    (x : V ι) (hx : ‖x - Pi.single (src j) k‖ ≤ B) :
    100 * m.detBlur ≤ ‖(A.val - 1) *ᵥ x‖ := by
  let a : V ι := Pi.single (src j) k
  let L := A.val - 1
  have hk := R.k_pos
  have h0 : k * (‖z‖ / 2) ≤ s * ‖L *ᵥ a‖ := by
    refine (mul_le_mul_of_nonneg_left (entry_low hs hf j hj) hk.le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (dst j)) hs.le))
    rw [show a = _ from (rfl : a = Pi.single (src j) k),mulVec_single]
    change _ ≤ s * ‖L (dst j) (src j) * k‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk]
    exact le_of_eq (by dsimp [L]; ring)
  have h1 : s * ‖L *ᵥ a‖ ≤ s * ‖L *ᵥ x‖ + k * ‖z‖ / 4 := by
    rw [show a = x - (x - a) by abel,mulVec_sub]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) hs.le).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      ((linfty_opNorm_mulVec ..).trans (mul_le_mul hf.bound hx (norm_nonneg _) (by positivity)))
      hs.le).trans ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ hs.ne']
    linarith [mul_le_mul_of_nonneg_right R.room (norm_nonneg z)]

  apply le_of_mul_le_mul_left _ hs
  change s * _ ≤ s * ‖L *ᵥ x‖
  linarith [R.gap,mul_le_mul_of_nonneg_left hz hk.le]

private lemma mellow (R : Range m s k B) (h : Λ.Thick B)
    {L : Matrix ι ι ℝ} (hL : ‖L‖ ≤ toll B)
    {x} (hx : (x,()) ∈ Λ.ml) (n : ‖x‖ ≤ 2*k) {w} (hw : 0 < w)
    (move : w ≤ ‖L *ᵥ x‖) :
    ∃ y, (y,()) ∈ Λ.ml ∧ ‖y‖ ≤ 100*k/8 ∧
      w ≤ ‖L *ᵥ y‖ ∧ ‖L *ᵥ y‖ ≤ w + 2*toll B*B := by
  have hb := R.pos
  have hp := toll_pos hb
  let v := w + toll B*B
  rcases le_total ‖L *ᵥ x‖ v with low|high
  · exact ⟨_,hx,by linarith [R.tall],move,
      low.trans (by unfold v; linarith [mul_pos hp hb])⟩
  let t := v / ‖L *ᵥ x‖
  have hz := hw.trans_le move
  have tp : 0 < t := div_pos (by unfold v; positivity) hz
  let p := t • x
  have np : ‖p‖ ≤ ‖x‖ := by
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hz).mpr high)
  have aim : ‖L *ᵥ p‖ = v := by
    unfold p
    rw [mulVec_smul,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    exact div_mul_cancel₀ _ hz.ne'
  obtain ⟨y,hy,b⟩ := approximate h p
  refine ⟨_,hy,by linarith [norm_sub_norm_le y p,R.tall],?_⟩
  have err : |‖L *ᵥ y‖ - v| ≤ toll B*B := by
    rw [← aim]
    refine (abs_norm_sub_norm_le ..).trans ?_
    rw [← mulVec_sub]
    exact (linfty_opNorm_mulVec ..).trans (mul_le_mul hL b (norm_nonneg _) hp.le)
  rw [abs_le] at err
  dsimp only [v] at err
  constructor <;> linarith

private lemma conflict (R : Range m s k B) (hs : 0 < s) (v : Volumes ι B D)
    (hf : Dial m (toll B) dst src s z A) (hz : sep m ≤ ‖z‖) (j) (hj : |z j| = ‖z‖)
    {Λ Λ' : Period ι} (h : Λ.Thick B) (h' : Λ'.Thick (2 * B))
    (incl : ∀ x, (x,()) ∈ Λ.ml → (lin A x,()) ∈ Λ'.ml) :
    Separated Λ.ml Λ'.ml D (100*k) m.detBlur := by
  obtain ⟨x,hx,c⟩ := approximate h (Pi.single (src j) k)
  have hk := R.k_pos
  have n : ‖x‖ ≤ 2*k := by
    have := (sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans c))
    rw [Pi.norm_single,Real.norm_eq_abs,abs_of_pos hk] at this
    linarith [R.tall]
  obtain ⟨x,hx,n,lo,hi⟩ := mellow R h hf.small hx n (by positivity)
    (shift_low R hs hf hz j hj x c)
  refine ⟨⟨(x,()), hx, n,?_⟩,v _ _ h h'⟩
  rintro ⟨y,_⟩ hy
  by_contra! hy'
  change ‖x-y‖ < 100*m.detBlur at hy'
  have eq : lin A x - x = (A.val-1) *ᵥ x := by simp [lin_apply,sub_mulVec]
  have eq' : lin A x = y := by
    apply spacing h' (incl x hx) hy
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ h'.nonneg) R.spacing
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    rw [eq]
    linarith
  rw [← eq',norm_sub_rev,eq] at hy'
  exact lo.not_gt hy'

lemma transport [Nonempty (Fin d)] [Nonempty ι]
    (R : Range m s k B) (hs : 0 < s) (v : Volumes ι B D)
    (hf : Dial m (toll B) dst src s z A) (hz : sep m ≤ ‖z‖)
    (hi : ‖(A⁻¹).val - 1‖ ≤ toll B)
    (thick : E.Thick B)
    {T U : Traj p ι} {t} (he : E.Bounds T t) (hu : U.Sane)
    (see : T.See U A t) :
    ∃ F : Env p ι, F.Bounds U t ∧ F.Thick (2 * B) ∧
      Separated E.dest.J0 F.dest.J D (100*k) m.detBlur := by
  have n : ‖A.val‖ ≤ 2 := by
    have := sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans (hf.small.trans (min_le_left (1/2) _)))
    rw [norm_one] at this
    linarith
  have i : ‖(A⁻¹).val‖ ≤ 2 := by
    have := sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans (hi.trans (min_le_left (1/2) _)))
    rw [norm_one] at this
    linarith
  obtain ⟨q,w,rfl⟩ := see
  obtain ⟨j,hj'⟩ := Finite.exists_max (fun i => |z i|)
  have hj : |z j| = ‖z‖ := le_antisymm (norm_le_pi_norm z j)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hj')
  have g := thick.top
  have b := thick.bot
  rw [he.eq] at g b
  have g' := (w.away.atP (g := E.g) rfl).thick n i g
  refine ⟨⟨U.Λ,_,_⟩,⟨rfl,w.bounds hu.step he.bounds⟩,?_,?_⟩
  · exact ⟨g', (w.away.atP rfl).thick n i b⟩
  unfold Env.dest
  rw [mark_J0 _ he.ok, he.eq]
  refine conflict R hs v hf hz j hj b g' (fun x hx => ?_)
  exact (w.away.atP (g := E.g) rfl).ml.mpr (T.Λ.ml_atP_mono he.ok hx)

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Console
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Production
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Join
import OAI.ArithmeticGeometry.Langlands.IntegerMap
import OAI.NumberTheory.Langlands.BallField
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Splicing desk pulse segments

Arithmetic seam for the production theorem. Elementary split
source; rational tail extends the segment without double-paying
the ramp deficit; literal costs for delivery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open ArithmeticGeometry.Langlands ArithmeticIntersections

open NumberField MT Chain
open Real hiding Angle

variable {K : GField} {W : Web} {S : Desk W K} {T : Desk W Q}

/-- Obtain field residue split from no coincident reductions. -/
lemma split_of_uncolored {p : Nat.Primes} {σ : K →+* Cp p} (h : Slots.Uncolored K σ) :
    Nonempty (CRT K p) := by
  have : CharP (resField (Cp p)) (p:ℕ) := by
    rw [CharP.charP_iff_prime_eq_zero p.2,
      ← map_natCast (unitBall.residue (Cp p)),unitBall.residue_eq_zero]
    change ‖(p : Cp p)‖ < 1
    rw [← map_natCast (algebraMap ℚ_[p.val] (Cp p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
  let f := fun a : K.G => integerMap (σ.comp a.toAlgHom.toRingHom)
  apply CRT.exists (fun a => (unitBall.residue _).comp (f a))
  intro a b e
  apply h
  intro x
  have hz : unitBall.residue _ (f a x - f b x) = 0 :=
    (map_sub ..).trans (sub_eq_zero.mpr (DFunLike.congr_fun e x))
  exact unitBall.residue_eq_zero.mp hz

lemma Desk.Ready.split (h : S.Ready) : Nonempty (CRT K W.p) := by
  rw [← h.zoomPrime]
  exact split_of_uncolored h.zoomClear

section
variable {J : Band K.G} {k : ℕ} {H : ℝ}

lemma Desk.Covers.ramp_le (h : T.Covers S)
    (hs : S.Ready) {l u : ℝ} (sub : J ≤ .Ico l u)
    (i f) :
    (S.ramp J k H i).pull f ≤ T.ramp (.Ico l u) k H i := by
  apply le_trans (Echo.pull_mono _ (hs.ramp_mono sub k H i))
  unfold ramp Slots.ramp Slots.step
  rw [Echo.pull_finset_sup]
  exact Finset.sup_mono_fun (fun _ _ => h i f l u _ _)

def Half {G : Type} (J : Band G) [Finite G] (k : ℕ) (H : ℝ) :=
  J.mass * k * H / 2

variable [FineWeb W]

lemma Desk.Ready.fee_ramp (h : S.Ready) (hk : 1 ≤ k) (hH : 0 ≤ H) :
    Half J k H ≤ (S.ramp J k H W.z).fee W.δ := by
  have g := (h.active W.z).toGeometry
  rw [Echo.fee,ramp, g.ramp_len _ _ (by omega) hH, MeasureTheory.probReal_univ,
    g.ramp_sq _ _ (by omega) hH, MeasureTheory.probReal_univ]
  have := J.mass_nonneg
  apply le_add_of_le_of_nonneg _ (mul_nonneg W.nonneg (by positivity))
  unfold Half
  nlinarith

abbrev Train (S : Desk W K) (J : Band K.G) (k : ℕ) (H : ℝ) (n : ℕ) (w loss : ℝ) :=
  Segment (S.ramp J k H) H 0 n w (Half J k H + loss)

variable {a b n : ℕ} {loss w : ℝ}

omit [FineWeb W] in
lemma Train.relax (h : Train S J k H n w loss) {w' loss'} (hw : w ≤ w') (hl : loss ≤ loss') :
    Train S J k H n w' loss' :=
  h.weaken hw (add_le_add le_rfl hl)

/-- Splice a rational tail in parallel, overlapping k digits. -/
lemma Train.splice (h : Train S J k H a w loss)
    (hs : S.Ready) (ht : T.Ready) (cov : T.Covers S)
    {v} (basis : BasisCost K v) {l u w' loss'}
    (tail : Train T (.Ico l u) k H b w' loss')
    (short : (Band.Ico (G := Q.G) l u).span ≤ W.L)
    (sub : J ≤ .Ico l u) (hk : 1 ≤ k) (hH : 0 ≤ H)
    (ha : k ≤ a) (hb : k ≤ b)
    {w''} (hw : w ≤ w'') (hw' : ((a:ℝ)-k)*W.L + (w' + v) ≤ w'') :
    Train S J k H (a-k+b) (w''+1) (loss + K.d * loss') := by
  have tr : Segment (T.ramp (.Ico l u) k H) H k b w' loss' := by
    apply (tail.trim hH hb (ht.ramp_depth short _ hH)).weaken le_rfl
    linarith only [ht.fee_ramp (J := .Ico l u) hk hH]
  have tb := (tr.basis basis (cov.ramp_le hs sub)).shift (a-k) (fun i => hs.ramp_mul ..)
  rw [Nat.sub_add_cancel ha,Nat.cast_sub ha] at tb
  unfold Train
  rw [← add_assoc]
  exact (h.weaken hw le_rfl).concat (tb.weaken hw' le_rfl)

structure Fixed (K : GField) (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  basis : BasisCost K f
  literal (p : Nat.Primes) (n : ℕ) :
    Fits (OKMod.rep : Word K p n → 𝓞 K) (n * log (p:ℕ) + f)

lemma fixed (K : GField) : ∃ f, Fixed K f := by
  obtain ⟨v,hv,b⟩ := exists_basisCost K
  obtain ⟨w,hw,l⟩ := literal_loss K
  exact ⟨v+w,add_nonneg hv hw,
    fun r x hx => (b _ _ hx).mono (exp_le_exp.mpr (by linarith)),
    fun p n => (l p n).mono (by linarith)⟩

/-- Delivery with log-size excess plus fixed costs bounded by z.
May truncate train precision back to `m`. -/
lemma Train.deliver (h : Train S J k H a w loss)
    (hs : S.Ready) (hH : 0 ≤ H)
    {f z} (fix : Fixed K f) (hf : f + 2 ≤ z)
    {m r : ℕ} (hma : m ≤ a)
    (mode : (m = r ∧ b = n) ∨ (m = b ∧ r = n ∧ r ≤ m))
    (hw : w + 2 ≤ b*W.L + z)
    (hb : k * log W.R ≤ b*W.L)
    {E} (pay : loss + K.d * (z + W.L) * chi W.δ H < k^2 * E / W.c) :
    Delivery S J H k n r E := by
  let e := ⌈z / W.L⌉₊
  refine ⟨m,b,e,b*W.L+z-2,_,mode,
    (h.back hH (Nat.zero_le _) hma).weaken (by linarith) le_rfl,?_,?_,?_,?_⟩
  · apply (fix.literal _ _).mono
    change n * W.L + f ≤ _
    have hle := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : n ≤ b)) W.L_pos.le
    linarith
  · intro i
    apply (fix.literal _ _).mono
    have hi := log_le_log (by exact_mod_cast (S.p i).2.pos) (hs.small i)
    linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)]
  · rw [add_mul]
    linarith [(div_le_iff₀ W.L_pos).mp (Nat.le_ceil (z/W.L))]
  · have hz : 0 ≤ z := by linarith [fix.nonneg]
    have el : e * W.L ≤ z + W.L := by
      have le : e ≤ z / W.L + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg hz W.L_pos.le)).le
      linarith [mul_le_mul_of_nonneg_right le W.L_pos.le,
        div_mul_cancel₀ z W.L_pos.ne']
    rw [Half,add_assoc]
    gcongr
    apply lt_of_le_of_lt _ pay
    rw [bill]
    have := chi.nonneg W.nonneg hH
    gcongr

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

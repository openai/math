module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Piece

/-!
# High pulse: packed bit stage

Buy a single padded marker on the sum, then cast pieces across
homes in parallel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle
open Finset

namespace Peak.Valid

open High

variable {W : Web} [FineWeb W] {P : Peak W}
    {R : Rail P.X} {a b : R.Row Q} {s t : Set ℕ}

structure Bundle (P : Peak W) (R : Rail P.X) (t : Set ℕ) (d : Deal W)
    (y g : R.Row Q) (w : ℝ) : Prop where
  packet : Packet W t R.C y
  fits (j) : Fits (y j) w
  hit {i} {m : Model (W.B i)} :
    d.ask i m → ∀ j, m.Ear (P.target i) (y j)
  peel {m} : d.pool m → ∀ j,
    Flame m (R.C j) P.H (y j - (W.p : Letter)^P.base * g j)

variable (h : P.Valid)
include h

omit [FineWeb W] in
lemma home_count (R : Rail P.X) : R.n ≤ exp P.u := R.bound.trans h.toOpen.count

lemma depth_fit :
    P.S.box P.I 1 P.light W.z ≤ depth (W.B W.z) Q W.p P.b P.light := by
  apply Echo.Fits.le_tap _ (h.ready.box_bound _ _ h.hot _)
  exact (congrArg (fun n => (P.S.box P.I 1 P.light W.z).Fits (redAdd Q W.p n))
    (mul_one P.b)).mp (h.ready.zoomFits Set.univ 1 P.light h.span)

lemma padding (hst : Space s t) {e : R.Row Q}
    (be : Packet W s R.D e) (he : ∀ j, IsBit (e j)) :
    ∃ (d : Deal W) (γ : R.Row Q),
      d.Step s t P.padFee ∧ Packet W t R.D γ ∧ (∀ j, Fits (γ j) P.w) ∧
      (∀ i m, d.ask i m → ∀ j,
        m.Ear (P.S.box P.I 1 P.light i) (marker P.N (e j) (γ j))) ∧
      ∀ m, d.pool m → ∀ j, Warm m P.light (γ j) := by
  let y : R.Row Q := fun j => P.N * e j
  have by' : Packet W s R.D y := be.map ((P.N : 𝓞 Q) * ·)
  have wy (j) : Fits (y j) P.q :=
    ((Fits.natCast (exp_q P).le).mul (he j).fits).mono (add_zero _).le
  have dig (j) : Pulse.digits W.p P.b (y j) = 0 := by
    funext i
    simp only [Pi.pow_apply, map_pow, y, digits_apply, Pi.mul_apply, Pi.natCast_apply, N, map_mul,
      map_natCast, Nat.cast_pow, word_pow_zero _ _ h.digits, zero_mul, Pi.zero_apply]
  have uni : UniformFee (P.S.box P.I 1 P.light) :=
    fun i => by rw [h.ready.marker_fee _ h.hot,h.ready.marker_fee _ h.hot]
  obtain ⟨γ,d,p,w,step,ask,pad⟩ :=
    h.quote.add_pad uni h.hot h.depth_fit hst R.sep by' wy dig h.pad h.big.q_ge
      (by simpa using h.home_count R)
  refine ⟨d,γ,step.weaken ?_,p,w,?_,pad⟩
  · have nn : 0 ≤ bill W Q P.light P.b := by
      have := chi.nonneg W.nonneg h.hot
      have := W.L_pos
      unfold bill
      positivity
    unfold padFee
    gcongr
    exact sub_le_comm.mp R.mass_drive.1
  · intro i m hm
    rw [ask] at hm
    have pkt := (by'.mono hst.st).add p R.sep.region
    exact R.sep.box (pkt.typed i m) (h.ready.active i) hm

lemma pieceFee_nonneg : 0 ≤ P.pieceFee := by
  have : 0 ≤ P.U := le_trans (by norm_num) h.gate.1
  have := chi.nonneg W.nonneg h.guard_nonneg
  have := chi.nonneg W.nonneg h.hH
  unfold pieceFee per
  positivity

lemma packed_bit (hm : R.m = 1)
    (hst : Space s t) (ha : Packet W s R.A a) (wa : ∀ j, Fits (a j) P.w)
    {e : R.Row Q} (be : Packet W s R.D e) (he : ∀ j, IsBit (e j)) :
    ∃ d : Deal W, d.Step s t P.bitFee ∧
      ∃ y, Bundle P R t d y (fun j => a j * e j) P.pieceSize := by
  obtain ⟨u,hsu,hut⟩ := hst.half
  obtain ⟨p,γ,hp,bg,wg,mark,pad⟩ := h.padding hsu be he
  let post := fun j d => ∃ y, Piece P (R.get j) t (a j) (e j) (γ j) d y
  have jobs (j) (_ : j ∈ univ) (v) (huv : Space u v) (hvt : v ⊆ t) :
      ∃ d : Deal W, d.Step u v P.pieceFee ∧ post j d := by
    have ba := (ha j).mono hsu.st
    rw [Rail.A,hm] at ba
    obtain ⟨d,hd,y,hy⟩ := h.piece (R.good j) huv ba (wa j) (he j)
      ((be j).mono hsu.st) (bg j) (wg j)
    exact ⟨d,hd,y,{hy with beam := hy.beam.mono hvt}⟩
  obtain ⟨d,step,done⟩ := parallel hut _ post (fun _ => P.pieceFee) jobs
  choose y hy using (fun j => done j (mem_univ j))
  refine ⟨_,(hp.add step).weaken ?_,y,fun j => (hy j).beam,
    fun j => (hy j).fits,?_,?_⟩
  · rw [bitFee, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right R.bound h.pieceFee_nonneg)
  · rintro i m ⟨hp,hd⟩ j
    exact (hy j).hit ((Deal.ask_sum ..).mp hd j (mem_univ j)) (mark _ _ hp j)
  · rintro m ⟨hp,hd⟩ j
    exact (hy j).peel ((Deal.ask_sum ..).mp (step.good.claim _ hd) j (mem_univ j))
      (pad _ hp j)

omit [FineWeb W] in
lemma bit_fits {i} (hi : i ∈ range P.bits) :
    Fits (2^i : Letter) P.w := by
  have b : Fits (2 : Letter) 1 := by
    have e := Fits.natCast (a := 2) (K := Q) (X := Ω) (w := 1)
      (by norm_num; linarith [Real.add_one_le_exp 1])
    simpa using! e
  apply (b.pow i).mono
  rw [mul_one]
  exact le_trans (by exact_mod_cast (mem_range.mp hi).le) h.bit_w

lemma packet (hm : R.m = 1)
    (hst : Space s t) (hin : R.Input W s a b) (wa : ∀ j, Fits (a j) P.w) :
    ∃ (d : Deal W) (y g : R.Row Q),
      d.Step s t (P.bits * P.bitFee) ∧
      Bundle P R t d y g (P.base * W.L + 6*P.w) ∧
      ∀ j, Pulse.digits W.p 1 (g j) = Pulse.digits W.p 1 (a j * b j) := by
  let e := fun i j x => bit W.p i (b j x)
  let g := fun i j => a j * e i j
  let post := fun i d => ∃ y, Bundle P R t d y (g i) P.pieceSize
  have jobs (i) (_ : i ∈ range P.bits) u (hsu : Space s u) (hut : u ⊆ t) :
      ∃ d : Deal W, d.Step s u P.bitFee ∧ post i d := by
    obtain ⟨d,hd,y,hy⟩ :=
      h.packed_bit hm hsu hin.anchor wa (hin.drive.map (bit W.p i))
        (fun _ => isBit_bit _ _ _)
    exact ⟨d,hd,y,{hy with packet := hy.packet.mono hut}⟩
  obtain ⟨d,step,done⟩ := parallel hst _ post (fun _ => P.bitFee) jobs
  unfold post at done
  choose! y hy using done
  rw [sum_const,nsmul_eq_mul,card_range] at step
  refine ⟨_,fun j => ∑ i ∈ range P.bits, 2^i * y i j,
    fun j => ∑ i ∈ range P.bits, 2^i * g i j, step,⟨?_,?_,?_,?_⟩,?_⟩
  · intro j
    exact (Beam.combines (R.sep_out.region j)).sum
      (fun i hi => ((hy i hi).packet j).map (2^i * ·))
  · intro j
    have eq : P.base * W.L + 6*P.w = (P.w + P.pieceSize) + P.w := by
      unfold base pieceSize q
      push_cast
      ring
    rw [eq]
    exact Fits.sum (fun i hi => (h.bit_fits hi).mul ((hy i hi).fits j))
      (by rw [card_range]; linarith [h.bit_w,add_one_le_exp P.w])
  · intro l m hd j
    exact ear_sum (fun i hi => ((hy i hi).hit ((Deal.ask_sum ..).mp hd i hi) j).map
      (h.ready.ramp_mul _ _ _ _ (2^i)))
  · intro m hd j
    rw [mul_sum, ← sum_sub_distrib]
    apply Flame.sum
    intro i hi
    rw [mul_left_comm _ (2^i), ← mul_sub]
    exact ((hy i hi).peel ((Deal.pool_sum ..).mp hd i hi) j).map
      (AddMonoidHom.mulLeft (2^i))
  · intro j
    funext x
    dsimp only
    rw [digits_apply,digits_apply,Finset.sum_apply]
    change red Q W.p 1 (∑ i ∈ range P.bits, 2^i * (a j x * e i j x)) =
      red Q W.p 1 (a j x * b j x)
    simp_rw [mul_left_comm _ (a j x)]
    rw [← mul_sum,map_mul,map_mul]
    exact congrArg _ (sum_bit W.p h.bits (b j x))

end Peak.Valid
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

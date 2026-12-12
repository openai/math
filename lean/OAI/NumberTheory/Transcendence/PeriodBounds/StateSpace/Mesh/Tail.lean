module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ProductTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FiniteTail

/-!
# Tail estimate on a finite band

Transfer a test on the comparator output back to a test on the inputs,
using D equivariance. Use a buffer: given tails on the input(s), pass
to an approximate product with a cold or hot tail cut less deep than
where we're testing. Charge for the uncertainty in the new hot digits
and core displacement (`ApproximationWitness.pay`).

* High test shears from the output tail into a hot register. Charge
  for that register increment given all input hot digits.
* Low test swaps a tail with a fresh cold register. Charge for
  the change to the core labels.

In both, leverage `Drift` entropy for rare-spill estimates, namely:
if real motion is small (even modular), and starting labels are uniform,
the entropy of the offset of all digits above a cut is controlled in
terms of how small that motion is compared to the scale of the cut.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift

open Arena Hush OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.MixedTate.Interpolation DigitBand Filter

variable [Digit]

/-- Parameters for comparing two tail offsets; coarse cut c, fine cut d.
We test the coarser cut for high tails, finer for low.
ε is entropy and δ is price of approximation per input. -/
private structure Gap (ι : Type) (c d : ℤ) (ε δ : ℝ) : Prop where
  room : 2*tick d ≤ tick c
  entropy : hail ι (2*tick d / tick c) ≤ ε
  nonneg : 0 ≤ δ

variable {ι : Type} {c d : ℤ} {ε δ : ℝ}

private theorem Gap.nonneg' (h : Gap ι c d ε δ) : 0 ≤ ε := (hail_nonneg ..).trans h.entropy

variable [Finite ι] {B : DigitBand ι}

private theorem Gap.offset (h : Gap ι c d ε δ) {Ω : Type} [Alphabet Ω]
    (f g : Ω → Labels B) (hf : Fair f) (m : ∀ a, DriftAlong (tick d) (g a - f a)) :
    shannon (fun a => head c (g a) - head c (f a)) ≤ ε := by
  refine (hail_bound hf ?_ h.room (fun a => (m a).mono ?_)).trans h.entropy
  · exact mul_nonneg (by norm_num) (tick_pos _).le
  · linarith [tick_pos d]

variable [Arena.Facts] {A : Arena} [A.FlagInterpolation] {t : Therm} {w K : ℝ}

private theorem high (h : Gap ι c d ε δ)
    {Ω X R : Type} [Alphabet Ω] [AddCommGroup X] {v : A Ω}
    {k : Ω → X} {f : Ω → R}
    (hs : ApproximationWitness t v k f (2*δ+2*δ))
    (target : Ω → Labels B) (uf : Fair target)
    (m : ∀ a b, f a = f b → DriftAlong (2*tick d) (target a - target b)) :
    toll (v ⊠ A.anchor _ t.u) (shear (fun a => head c (target a))) ≤
      2*(2*δ+2*δ) + 4*t.width*√(ε+ε) := by
  refine hs.hot.pay _ ?_
  refine (due_mono (packet := fun a => head c (target a.1)) ?_).trans ?_
  · rintro ⟨u,v⟩ ⟨u',v'⟩ same msg
    change (f u,v) = (f u',v') at same
    obtain ⟨e,rfl⟩ := Prod.mk.inj same
    simp [msg,e]
  · refine le_add_of_le_of_nonneg ((hail_predict (fair_fst.then uf) _ ?_ h.room ?_).trans h.entropy)
      h.nonneg'
    · exact mul_nonneg (by norm_num) (tick_pos _).le
    · exact fun _ _ e => m _ _ (congrArg Prod.fst e)

variable [A.Fold] [CropFacts] {x y : A (Labels B)}

private theorem BothHigh (hx : Caps t.l t.u x) (hy : Caps t.l t.u y)
    (h : Gap ι c d ε δ)
    (pay : 2*(2*δ+2*δ) + 4*t.width*√(ε+ε) ≤ K) :
    ((B.Split t .high d x δ ∨ B.Split t .high d y δ) →
      B.Split t .high c (highOut x y) K) ∧
    (B.Split t .high d x δ → B.Split t .high d y δ →
      B.Split t .high c (lowOut x y) K) := by
  let s := B.cut (fun _ => d)
  let p := mistHigh (B.cut (fun _ => c))
  have sm : tick d ≤ 2*tick d := by linarith [tick_pos d]
  have nn : 0 ≤ 2*δ := mul_nonneg (by norm_num) h.nonneg
  constructor
  · intro hor
    have f := hx.highOut hy; rw [max_self,max_self] at f
    apply mist_high _ f.upper
    refine le_trans ?_ pay
    rcases hor with a|a
    · rw [highOut, ← (firstChart_eq (hx.pack hy)).2]
      refine (toll_K ..).trans ?_
      rw [show sendK (firstChart _) p = shear (fun a => head c a.1) by
        ext a : 1; simp [p, sendK_apply, mistHigh, head]]
      refine high h ((parcel_hi s hx a).pack ((ApproximationWitness.core hy).error nn)) _ fair_fst ?_
      exact fun _ _ e => (head_drift (k:=d) (congrArg Prod.fst e)).mono sm
    · refine (toll_K (diffChart _) ..).trans ?_
      rw [show sendK (diffChart _) p = shear (fun a => head c a.2) by
        ext a : 1; simp [p, sendK_apply, mistHigh, head]]
      refine high h (((ApproximationWitness.core hx).error nn).pack (parcel_hi s hy a)) _ fair_snd ?_
      exact fun _ _ e => (head_drift (k:=d) (Prod.mk.inj e).2).mono sm
  · intro a b
    have f := hx.lowOut hy; rw [min_self,min_self] at f
    apply mist_high _ f.upper
    refine le_trans ((toll_Q (diffChart _) ..).trans ?_) pay
    rw [show sendQ (diffChart _) p = shear (fun a => head c (a.1-a.2)) by
      ext a : 1; simp [p, sendQ_apply, mistHigh, head]]
    refine high h ((parcel_hi s hx a).pack (parcel_hi s hy b)) (fun a => a.1-a.2)
      ((fair (diffChart _)).then fair_fst) ?_
    intro u v e
    have du : DriftAlong (tick d) (u.1 - v.1) := head_drift (congrArg Prod.fst e)
    have dv : DriftAlong (tick d) (u.2 - v.2) := head_drift (Prod.mk.inj e).2
    rw [show u.1-u.2-(v.1-v.2) = u.1-v.1 + -(u.2-v.2) by abel, two_mul]
    exact du.add dv.neg

omit [A.Fold] [CropFacts] in
/-- Two cold approximate parcels: charge for the two relevant core displacements. -/
private theorem low {X Y R : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet R]
    {k : Labels B → X} {l : Labels B → Y}
    (hx : ApproximationWitness t x k (fun _ => ()) (2*δ))
    (hy : ApproximationWitness t y l (fun _ => ()) (2*δ))
    (p : Equiv.Perm ((Labels B × Labels B) × R))
    (h : shannon (fun a => k (p a).1.1 - k a.1.1) ≤ ε)
    (g : shannon (fun a => l (p a).1.2 - l a.1.2) ≤ ε) :
    toll ((x ⊠ y) ⊠ A.anchor R t.l) p ≤ 2*(2*δ+2*δ) + 4*t.width*√(ε+ε) := by
  apply (hx.pack hy).cold.pay
  refine le_trans (due_via _ ?_) ((shannon_pair_le ..).trans (add_le_add h g))
  exact fun _ _ _ e => Prod.ext e (Subsingleton.elim ..)

omit [Finite ι] [Facts] [CropFacts] in
private theorem passive (u : Gap ι c d ε δ) {X Ω : Type} [AddCommGroup X] [Alphabet Ω]
    (f g : Ω → X) (h : ∀ a, f a = g a) :
    shannon (fun a => g a - f a) ≤ ε := by simpa [h] using u.nonneg'

private theorem BothLow (hx : Caps t.l t.u x) (hy : Caps t.l t.u y)
    (h : Gap ι c d ε δ)
    (pay : 2*(2*δ+2*δ) + 4*t.width*√(ε+ε) ≤ K)
    (P Q : Prop) (u : P → B.Split t .low c x δ) (v : Q → B.Split t .low c y δ) :
    GatePrice t B x y P Q d K := by
  let s := B.cut (fun _ => c)
  have nn : 0 ≤ 2*δ := mul_nonneg (by norm_num) h.nonneg
  intro R _ p k
  have slip (z) : DriftAlong (tick d) ((p z).1 - z.1) := head_drift (k z)
  dsimp only
  refine ⟨fun a => ⟨toll_Q (diffChart _) .., le_trans ?_ pay⟩, ?_, ?_⟩
  · replace a := u a
    refine low (parcel_lo s hx a) ((ApproximationWitness.core hy).error nn) _
      (h.offset _ _ (fair_fst.then fair_fst) ?_) (passive h _ _ (fun _ => rfl))
    rintro ⟨⟨u,v⟩,z⟩
    convert slip (u-v,z) using 1
    simp only [sendQ_apply, diffChart_symm_apply, diffChart_apply]
    abel
  · intro a
    replace a := v a
    rw [lowOut, ← (firstChart_eq (hx.pack hy)).1]
    refine ⟨toll_Q (firstChart _) .., le_trans ?_ pay⟩
    refine low ((ApproximationWitness.core hx).error nn) (parcel_lo s hy a) _
      (passive h _ _ (fun _ => rfl)) (h.offset _ _ (fair_fst.then fair_snd) ?_)
    rintro ⟨⟨u,v⟩,z⟩
    convert (slip (u-v,z)).neg using 1
    simp only [sendQ_apply, firstChart_symm_apply, firstChart_apply]
    abel
  · intro a b
    replace a := u a
    replace b := v b
    rw [highOut, ← (firstChart_eq (hx.pack hy)).2]
    refine ⟨toll_K (firstChart _) .., le_trans ?_ pay⟩
    refine low (parcel_lo s hx a) (parcel_lo s hy b) _
      (h.offset _ _ (fair_fst.then fair_fst) ?_) (h.offset _ _ (fair_fst.then fair_snd) ?_)
    · exact fun a => slip _
    · rintro ⟨⟨u,v⟩,z⟩
      convert slip (u,z) using 1
      simp only [sendK_apply, firstChart_symm_apply, firstChart_apply]
      abel

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open ThermalShift

public theorem Bond.decay_tick [Digit] :
    Decays fun n => tick (-(n:ℤ)) := by
  simpa only [tick_neg, tick_nat] using
    Decays.radix (b:=Digit.val) (by exact_mod_cast Digit.prime.one_lt)

public theorem Bond.Decays.hail {f : ℕ → ℝ}
    (h : Bond.Decays f) (ι : Type) : Bond.Decays fun n => hail ι (f n) :=
  ((h.const_mul 2).sqrt.mul_const _).const_mul _

public theorem tick_double [Digit] {c d : ℤ} (h : d < c) :
    2 * tick d ≤ tick c := by
  apply le_trans _ (tick_strict.monotone (show 1 + d ≤ c by omega))
  rw [tick_add, tick_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Digit.prime.two_le) (tick_pos _).le

public theorem tick_div [Digit] (c d : ℤ) : tick d / tick c = tick (d-c) := by
  rw [sub_eq_add_neg, tick_add, tick_neg, div_eq_mul_inv]

private theorem gap_eq [Digit] (ι : Type) {δ : ℝ} (g : 0 ≤ δ)
    (c d : ℤ) (j : ℕ) (hj : 1 ≤ j) (dj : d + j ≤ c) :
    Gap ι c d (hail ι (2 * tick (-(j:ℤ)))) δ := by
  refine ⟨tick_double (by omega), ?_, g⟩
  rw [mul_div_assoc, tick_div]
  unfold hail
  gcongr
  · exact width_nonneg _
  · exact tick_strict.monotone (by omega)

open DigitBand Filter

public theorem GateClaim.of_prerequisites [Arena.Facts] [CropFacts] : GateClaim := by
    intro _ ι _ w a
    let δ (i : ℕ) := a.fee (i/2)
    let ε (i : ℕ) := hail ι (2 * tick (-((i/2 : ℕ):ℤ)))
    have hd : Bond.Decays δ := a.decay_fee.half
    have he : Bond.Decays ε := (Bond.decay_tick.half.const_mul 2).hail _
    have sum : Bond.Decays (fun i => 2*(2*δ i+2*δ i) + 4*w*√(ε i + ε i)) :=
      (((hd.const_mul _).add (hd.const_mul _)).const_mul _).add ((he.add he).sqrt.const_mul _)
    apply Eventually.exists (f:=atTop)
    filter_upwards [sum.major, Bond.long (2*(a.delay+1))] with b pay delay
    intro A _ _ t hw B j x y hx hy
    have pay' (i) : 2*(2*δ i+2*δ i) + 4*t.width*√(ε i + ε i) ≤ b.fee i := by
      apply le_trans _ (pay i); gcongr
    have high (i : ℕ) (hi : b.delay ≤ i) :
        Gap ι (Tail.high.cut j i) (Tail.high.cut j (i/2)) (ε i) (δ i) :=
      gap_eq _ (a.fee_nonneg _) _ _ (i/2) (by omega) (by simp [Tail.cut]; omega)
    have low (i : ℕ) (hi : b.delay ≤ i) :
        Gap ι (Tail.low.cut j (i/2)) (Tail.low.cut j i) (ε i) (δ i) :=
      gap_eq _ (a.fee_nonneg _) _ _ (i/2) (by omega) (by simp [Tail.cut]; omega)
    have inner (i : ℕ) (hi : b.delay ≤ i) : a.delay ≤ i/2 := by omega
    exact ⟨fun o i h => (BothHigh hx hy (high i h) (pay' i)).1
        (o.imp (fun r => r _ (inner i h)) fun r => r _ (inner i h)),
      fun p q i h => (BothHigh hx hy (high i h) (pay' i)).2 (p _ (inner i h)) (q _ (inner i h)),
      (firstChart_eq (hx.pack hy)).1, (firstChart_eq (hx.pack hy)).2,
      fun i h => BothLow hx hy (low i h) (pay' i) _ _
        (fun p => p _ (inner i h)) (fun p => p _ (inner i h))⟩

public theorem DigitBand.FiniteTailLaw.of_prerequisites (g : GateClaim) [CropFacts] :
    FiniteTailLaw where
  tail_estimates := by
    intro _ ι _ w a
    obtain ⟨b,h⟩ := g ι w a
    use b
    intro A _ _ t hw B j x y hx hy
    obtain ⟨u,v,_,_,l⟩ := h A t hw B j x y hx hy
    refine ⟨u,v,?_,?_⟩
    · intro o i hi
      apply rinse_low
      obtain ⟨g,g',_⟩ := l i hi _ _ (rinse_keep _)
      rcases o with p|p
      · exact (g p).1.trans (g p).2
      · exact (g' p).1.trans (g' p).2
    · intro m n i hi
      apply rinse_low
      have h := (l i hi _ _ (rinse_keep _)).2.2 m n
      exact h.1.trans h.2

public theorem DigitBand.FiniteTailFacts.of_prerequisites [FiniteTailLaw] :
    FiniteTailFacts := ⟨inferInstance⟩

end OAI.NumberTheory.Transcendence.PeriodBounds

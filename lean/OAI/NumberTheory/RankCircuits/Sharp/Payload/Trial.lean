module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Radio
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Mixer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

/-- A sufficiently large bound parameter. -/
structure Enough (U : ℝ) : Prop where
  count : (Fintype.card s.Sensor : ℝ) ≤ U
  gap : 1/U ≤ s.dust * s.floor
  hi (i σ) : s.precision i σ ≤ U

lemma enough : ∀ᶠ U in atTop, s.Enough U := by
  have high : ∀ᶠ U in atTop, ∀ i σ, s.precision i σ ≤ U :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (Fintype.card s.Sensor : ℝ),
    eventually_ge_atTop (1/(s.dust*s.floor)), eventually_gt_atTop 0, high] with U a b c h
  exact ⟨a, (div_le_iff₀ c).mpr (by
    rwa [mul_comm, ← div_le_iff₀ (mul_pos s.dust_pos s.floor_pos)]), h⟩

structure Trial where
  radio : ∀ j, s.Radio j
  k : ℕ
  responses : Responses K
  mixer : s.Mixer (fun j => responses (radio j).address) k
  b : Band
  fit : Fit s.a b

namespace Trial
variable {s} (d : s.Trial)

def w : s.Sensor → ℝ
  | .inl _ => s.wpre d.k
  | .inr (j, _) => (d.radio j).w

def center : s.Sensor → s.Msg d.k → 𝓞 K
  | .inl j, m => tint s.ϖ s.m j * (m.parcel j).val
  | .inr (j, _), m => (d.radio j).signal m

variable [IsTotallyComplex K]

def design : Design K where
  J := Row K
  owner := row
  pair := row_pair
  M := s.Msg d.k
  Message := s.Cue d.k
  post := s.post
  equiv := s.posting d.k
  v := s.v d.k
  I := s.Sensor
  band i := (s.spot i).band d.b
  w := d.w
  prec := s.precision
  fee := s.fee
  center := d.center
  goal i m := m.offset i + d.center i m
  pad := s.pad

def layout : Layout s.L d.design where
  k := d.k
  p j m := (Msg.parcel m j).val
  z := s.z d.k
  r := Msg.r
  T := s.Call
  atTok j := (d.radio j).address
  bit j m := Msg.digit m j
  coeff := d.mixer.coeff

lemma offset (i : d.design.I) (m : d.design.M) :
    (d.design.goal - d.design.center) i m = Msg.offset m i :=
  add_sub_cancel_right _ _

lemma close (i : d.design.I) (σ : Arch K) (m : d.design.M) :
    ‖σ ((d.design.goal - d.design.center) i m)‖ ≤ 1 := by
  rw [d.offset]
  rcases Msg.gap m i with h|⟨_,h⟩ <;> simp [h]

lemma unpad : d.design.unpad = s.bare := by
  classical
  ext i
  rw [Design.unpad, Finset.mem_sdiff]
  change s.Sensor at i
  change (i ∈ Finset.univ ∧ i ∉ s.pad) ↔ i ∈ s.bare
  simp [pad]

lemma good {U} (h : s.Enough U) :
    d.design.Good s.soft s.m s.L s.a d.b s.g s.C (overhead s.A s.H) U where
  entropy := by rw [d.unpad]; exact s.entropy d.k d.b
  count := h.count
  hard := s.roster_hard
  lower i := s.floor_ge.trans ((s.spot i).lower d.fit)
  upper i := (s.spot i).upper d.fit
  ratio i := (s.spot i).ratio d.fit
  gap i := h.gap.trans ((s.spot i).gap d.fit)
  lo := s.precision_ge
  hi := h.hi
  symm := s.precision_star
  errors := s.errors
  fee_pos := s.fee_pos
  fee_le := le_rfl
  forecast := by
    rintro (j|⟨j,n⟩) σ
    · exact forecast_zero _ _ _ _ _ _ (fun m => s.parcel_tint (Msg.parcel m j) j σ)
    · exact (d.radio j).forecast d.k _ ((s.sample n).lower d.fit) σ
  tiny := by
    rintro soft (j|⟨j,n⟩) σ m
    · exact s.parcel_tint (Msg.parcel m j) j σ
    · have hf : s.thin j = false := by simp [thin,soft]
      exact (d.radio j).tiny σ (by simp [hf]) m
  close := d.close

lemma lift (j) (m m') (h : 2^d.layout.k ∣ d.layout.p j m - d.layout.p j m') :
    d.layout.p j m = d.layout.p j m' :=
  congrArg Parcel.val (Parcel.recover (Msg.parcel m j) (Msg.parcel m' j) h)

lemma feed (j : s.Call) (n : Fin s.samples) :
    Feed d.design s.A (d.layout.atTok j) (d.layout.bit j) (Sum.inr (j,n)) (d.radio j).c where
  half := (d.radio j).half
  center := (d.radio j).decode
  normal x hx := (d.radio j).normal x hx
  special m := (d.radio j).special _ (fun σ => d.close (Sum.inr (j,n)) σ m)

lemma valid : d.layout.Valid s.ϖ s.soft s.m s.a d.b s.g s.A s.B s.C d.responses where
  bits j m := Msg.bits m j
  repr m := d.mixer.repr (Prod.fst m) (Prod.snd m).1
  injective := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    apply Msg.recover h.1 (fun j => congrFun h.2.1 j)
    intro i
    exact (d.offset i x).symm.trans ((congrFun h.2.2 i).trans (d.offset i y))
  gap i m := by rw [d.offset]; exact Msg.gap m i
  divisible := by
    rintro (j|⟨j,n⟩) h m
    · left
      change _ ∣ tint s.ϖ s.m j * _
      rw [tint, ite_eq_right (s.pad_prefix j h)]
      exact dvd_mul_right _ _
    · exact Or.inr ((d.radio j).signal_even m)
  lift := d.lift
  nonneg := s.z_nonneg d.k
  size j m := s.parcel_size (Msg.parcel m j)
  pre j := by
    refine ⟨Sum.inl j, s.central.supplies d.fit 1 ?_, fun _ => rfl, ?_⟩
    · simpa [central] using s.dust_pos.le
    · intro m x hx σ
      exact s.parcel_noisy (s.parcel_tint (Msg.parcel m j) j σ) (hx σ)
  tokens j := by
    change s.g ≤ s.t j
    linarith [s.precise j,s.g0]
  budget := s.budget
  booster j u lo hi := by
    obtain ⟨n,hn⟩ := s.cover lo hi
    exact ⟨Sum.inr (j,n), (s.sample n).supplies d.fit u hn, _, d.feed j n⟩
  output x hx m := d.mixer.output x hx (Prod.fst m) (Prod.snd m).1

end Trial

lemma deliver [IsTotallyComplex K] (responses : Responses K) {U} (h : s.Enough U)
    (w₀ : ℝ) :
    ∀ᶠ k in atTop, ∀ b, Fit s.a b →
      ∃ d : Design K,
        d.Good s.soft s.m s.L s.a b s.g s.C (overhead s.A s.H) U ∧
        d.v = s.v k ∧ (∀ i, w₀ ≤ d.w i) ∧
        ∃ l : Layout s.L d, l.Valid s.ϖ s.soft s.m s.a b s.g s.A s.B s.C responses := by
  obtain ⟨r,hr⟩ := s.radios w₀
  filter_upwards [s.mixers (fun j => responses (r j).address),
    eventually_ge_atTop ⌈2*w₀⌉₊] with k mix hk
  intro b hb
  obtain ⟨mixer⟩ := mix
  let t : s.Trial := ⟨r,k,responses,mixer,b,hb⟩
  refine ⟨t.design,t.good h,rfl,?_,t.layout,t.valid⟩
  rintro (_|⟨j,_⟩)
  · change w₀ ≤ s.wpre k
    have : 2*w₀ ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    unfold wpre
    linarith [mul_le_mul_of_nonneg_left ln2_dn (Nat.cast_nonneg k), s.P0]
  · exact hr _

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

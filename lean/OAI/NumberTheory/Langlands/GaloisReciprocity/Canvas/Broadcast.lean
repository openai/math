module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Melody
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Workshop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.AirwavesAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSource.PitchPassage
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Broadcasting from the workshop
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real _root_.Filter Chamber

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {S : Song K} {C : Score S} {q : LieQuotient K}
    {g : Nat.Primes → Prop} {h : Nat.Primes → K}
    {Q : Pitch.Geo → Prop}

structure Signal (C : Score S) (q : LieQuotient K) (N : ℕ) : Prop where
  full : C.D = ⊤
  d : C.Damped q ((N : ℝ)^111/4)
  high : (N : ℝ)^110 ≤ (N : ℝ)^111/4
  horizon : (C.d : ℝ)* (N : ℝ)^81 ≤ (N : ℝ)^111/4
  amplitude : exp (C.d * (N : ℝ)^81) * √S.τ.dim ≤ exp ((N : ℝ)^83)

lemma signals [Stabilizers K] (hq : Heard S q) (hc : C.D = ⊤) :
    ∀ᶠ N in atTop, Signal C q N := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^111/4) atTop atTop :=
    ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (C.damped hq),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((C.d : ℝ) + √S.τ.dim))]
    with N hd hN hD
  have h1 : 1 ≤ (N : ℝ) := le_trans (by norm_num) hN
  have high : (N : ℝ)^110 ≤ (N : ℝ)^111/4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ)<4), pow_succ (N : ℝ) 110]
    gcongr
  have ha : (C.d : ℝ) * (N : ℝ)^81 + √S.τ.dim ≤ (N : ℝ)^82 :=
    calc
      _ ≤ (C.d : ℝ) * (N : ℝ)^81 + √S.τ.dim * (N : ℝ)^81 := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
      _ ≤ _ := by rw [← add_mul, pow_succ' (N : ℝ) 81]; gcongr
  refine ⟨hc, hd, high, (le_add_of_nonneg_right (sqrt_nonneg _)).trans
    (ha.trans ((pow_le_pow_right₀ h1 (by decide)).trans high)), ?_⟩
  apply (mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _ |>.trans_le (add_one_le_exp _))) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (ha.trans (pow_le_pow_right₀ h1 (by decide)))

variable {N : ℕ} {x : Pitch.Geo} {M : Mirror K x.K}

lemma Signal.track (hs : Signal C q N) (hp : TruePixel q M N x.C)
    (side : Side) :
    ∃ b : x.Addr → Fin C.r → ℝ,
      (∀ i, Audible ⟨N⟩ (b i)) ∧
      (∀ z : x.K.Z, |z.1.toAdd| ≤ (N : ℝ)^81 →
        Tunes ⟨N⟩ (M.ray C side z) (b (x.C.tag z))) := by
  have mem (z) : (M.up z).2 ∈ C.D := by rw [hs.full]; trivial
  let f (z : x.K.Z) := |z.1.toAdd| ≤ (N : ℝ)^81
  have small {z} (hz : f z) : (C.d : ℝ) * |(M.up z).1.toAdd| ≤ (C.d : ℝ) * (N : ℝ)^81 :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have loud {z} (hz : f z) : Audible ⟨N⟩ (M.ray C side z) := by
    rw [M.ray_up]
    intro j
    exact (Outline.coord_bound _ _).trans ((C.ray_bound side (mem z) (small hz)).trans hs.amplitude)
  have exists_read (i : x.Addr) : ∃ v, Audible ⟨N⟩ v ∧
      (∀ z, f z → x.C.tag z = i → Tunes ⟨N⟩ (M.ray C side z) v) := by
    by_cases h : ∃ z, f z ∧ x.C.tag z = i
    · obtain ⟨w, hw, rfl⟩ := h
      refine ⟨_, loud hw, fun z hz he => ⟨loud hz, loud hw, fun j => ?_⟩⟩
      rw [M.ray_up, M.ray_up]
      refine (Outline.coord_bound (C.ray side (M.up w) - C.ray side (M.up z)) j).trans
        ((hs.d.ray side ?_ (mem z) ((small hz).trans hs.horizon) ((small hw).trans hs.horizon)).trans
          (exp_le_exp.mpr (neg_le_neg hs.high)))
      rw [show -4 * ((N : ℝ)^111/4) = -((N : ℝ)^111) by ring]
      exact hp.resolution z w hz he
    · exact ⟨fun _ => 0, fun _ => by simp [exp_nonneg],
        fun z hz he => (h ⟨_, hz, he⟩).elim⟩
  choose b loud' tunes using exists_read
  exact ⟨b, loud', fun z hz => tunes _ _ hz rfl⟩

open _root_.NumberField InfinitePlace Inverse

lemma readout {E : Type} [Field E] [NumberField E] (f : E →+* ℝ) :
    ∃ r : Readout E, r.σ = f := by
  let τ := (algebraMap ℝ ℂ).comp f
  have hr : ComplexEmbedding.conjugate τ = τ :=
    RingHom.ext fun a => by simp [τ]
  have h : (mk τ).IsReal := by
    rw [isReal_mk_iff, ComplexEmbedding.isReal_iff]
    exact hr
  refine ⟨⟨_, h⟩, RingHom.ext fun a => ?_⟩
  apply Complex.ofReal_injective
  change (embedding_of_isReal h a : ℂ) = τ a
  rw [embedding_of_isReal_apply]
  rcases mk_eq_iff.mp (mk_embedding (mk τ)).symm with h|h
  · rw [← h]
  · rw [← h, hr]

variable {d k : ℕ} {H : HeightPack S.τ d g h} [NumberField H.E]
    {v : FinPlace H.E} {D : Set Nat.Primes}
    (P : PitchSource H (· ∈ D) v k)

open scoped RealInnerProductSpace _root_.Matrix

lemma played (hd : C.D = ⊤) (he : C.d = P.kit.s)
    (hr : M.Reflects S h) (hg : ∀ p ∈ D, x.K.good p) :
    P.kit.Play (algebraMap H.E ℝ)
      (M.ray C .low) (M.ray C .high) (SkyStep x.K) := by
  let B : Matrix (Fin S.τ.dim) (Fin S.τ.dim) ℂ →ₗ[ℝ] Fin C.r → ℝ :=
    ⟨⟨fun m => (C.V.f m).ofLp, fun a b => by rw [map_add]; rfl⟩,
      fun t m => by dsimp; rw [map_smul]; rfl⟩
  let A : Matrix (Fin S.τ.dim) (Fin S.τ.dim) ℂ →ₗ[ℝ] Fin C.r → ℝ :=
    ⟨⟨fun m => B mᴴ, fun a b => by simp⟩, fun t m => by simp⟩
  refine P.play_quot M.proj M.surj (M.v C) A B (fun y => ?_) (fun y => hr.v C y)
    (fun y z => ?_) (fun z => ?_) (fun z => ?_) ?_
  · rw [hr.v, S.τ.ρ_inv]; change _ = B ((_ᴴ)ᴴ); rw [Matrix.conjTranspose_conjTranspose]; rfl
  · rw [hr.v, hr.v,
      ← C.V.dot_v (x := y) (y := z) (by rw [hd]; trivial) (by rw [hd]; trivial)]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  · funext; rw [← he]
    simp [Mirror.ray, Tiles.Stage.tune, neg_mul]
  · rw [← he]; rfl
  · rintro p hp _ ⟨m, rfl⟩
    rw [Sky.disp, pow_one, hr.frob (hg p hp)]
    exact ⟨rfl, (isConj_iff.mpr ⟨m, rfl⟩).symm⟩

open Table Angular
variable [Stabilizers K] [Gateway] [TableAPI]
variable (W : Workshop Q S q g h)
include W

lemma lift (air : Airwaves Q)
    (hD : ∀ p ∈ D, g p) (hf : Dᶜ.Finite)
    (hc : C.pos = .low) (hd : C.D = ⊤) (he : C.d = P.kit.s)
    (hk : 0 < k) :
    TableLift D C.r P.kit.c := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨a, ha, hstudio⟩ := W.studio hc hd
  obtain ⟨r, hr⟩ := readout (algebraMap H.E ℝ)
  let m : Modem H.E := ⟨⟨v, r⟩, k, inferInstanceAs (Nontrivial (ResRing v.Comp k)), C.r⟩
  obtain ⟨t, ht, hn, hl⟩ :=
    air _ m hk S.τ.dim W.sung.dim _ hf P.kit 255 a (by
      filter_upwards [hstudio, signals W.heard hd] with n hs sig
      obtain ⟨x, L, M, z⟩ := hs
      obtain ⟨a, h1, h2⟩ := sig.track z.pixel .low
      obtain ⟨b, h3, h4⟩ := sig.track z.pixel .high
      have hg : ∀ p ∈ D, x.K.good p := fun p hp => z.good p (hD p hp)
      refine ⟨⟨x, L, ⟨⟨a, b⟩, M.ray C .low, M.ray C .high⟩⟩,
        z.kind, z.sound, hg, z.pixel.span, z.pixel.budget, z.climate,
        ⟨⟨h1, h3⟩, h2, h4, ?_⟩, z.armed⟩
      change P.kit.Play r.σ ..
      rw [hr]
      exact played P hd he z.reflects hg)
  subst D
  exact TableAPI.table (fun p hp j => hn.symm ▸ P.kit.period_c hp j)
    (fun _ => P.kit.even_c) ⟨_, fun _ => P.kit.zero_c⟩ hl

omit [Gateway] [TableAPI] in
private lemma frequent (v : Nat.Primes) : ∀ᶠ p : Nat.Primes in cofinite,
    g p ∧ 3 ≤ p.val ∧ v ≠ p := by
  have : ∀ᶠ p : Nat.Primes in cofinite, 3 ≤ p.val :=
    (Function.Injective.tendsto_cofinite Subtype.val_injective).eventually
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop _)
  filter_upwards [W.many, this, eventually_cofinite_ne v] with p a b c
  exact ⟨a, b, c.symm⟩

theorem pack (H : HeightPack S.τ d g h) (air : Airwaves Q)
    (hw : ∀ i, |S.freq i| ≤ d) : PackMelody H := by
  refine ⟨W.many, ?_⟩
  intro _ v
  let D : Set Nat.Primes := {p | g p ∧ 3 ≤ p.val ∧ v.p ≠ p}
  obtain ⟨V⟩ : Nonempty (Outline S.τ ⊤) := inferInstance
  obtain ⟨O⟩ := W.sung.chime.span _ le_top V
  have : NeZero S.τ.dim := ⟨W.sung.dim.ne'⟩
  have hf : D ∈ cofinite := frequent W _
  refine ⟨V.r, {w | w.p ∈ D},
    (Function.Injective.tendsto_cofinite FinPlace.ratEquiv.injective) hf, ?_⟩
  intro k hk
  obtain ⟨P⟩ := pitchSource H v (· ∈ D) (fun _ => id) k
  let C : Score S :=
    ⟨P.kit.s, fun i => (hw i).trans (by exact_mod_cast P.le_s), .low, ⊤, le_top, V, O⟩
  obtain ⟨f, hf⟩ := lift (C := C) P W air (fun p hp => hp.1) hf rfl rfl rfl hk
  refine ⟨f, hf.cyclic, hf.loc_const,
    fun w hw x a ha => hf.unramified w hw a ha x, fun w hw n => ?_,
    hf.finite_span, hf.card_span⟩
  obtain ⟨x, hx, hy⟩ := P.reduce hw n
  refine ⟨_, hx, ?_⟩
  change _ = f ((w.loc.galMap (AbsGal.aFrob _)) ^ n)
  rw [hy, ← map_pow, hf.reads w hw _ n]
  simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

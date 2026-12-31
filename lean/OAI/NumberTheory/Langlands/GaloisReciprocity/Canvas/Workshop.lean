module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Tour
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Gateway

/-!
# Workshop separator and synthesis

For every score we can prepare Sessions to the desired tempo.
The score itself is free to vary (notably the radial exponent).
For chamber support we also ask that a cheap Pitch pixel be
available and the scene be of the right kind for airwaves
(the predicate Q).

Consumers together with Angular Gateway:
* Tiles: supply of stages for heights.
* Chamber: armed rays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Angular Tiles
variable {S : Song K} {A : Sky}

open Filter
variable {J : Static}

structure TruePixel (q : LieQuotient K) (M : Mirror K A) (N : ℕ)
    (px : Pitch.Pixel A) : Prop where
  span : px.FiniteSpan
  budget : px.Budget ⟨N⟩ ((N : ℝ)^255)
  resolution (z w : A.Z) : |z.1.toAdd| ≤ (N : ℝ)^81 → px.tag z = px.tag w →
    near q (exp (-((N : ℝ)^111))) (M.up z) (M.up w)

structure Prepared (Q : Pitch.Geo → Prop) (q : LieQuotient K)
    (g : Nat.Primes → Prop) (h : Nat.Primes → K)
    (C : Score S) (pnt : ℝ) (m : ℕ) (T : ℝ)
    (F : Surface A J) (L : Climate J) (M : Mirror K A) : Prop where
  good (p) : g p → A.good p
  ready : Ready m F L
  session : Session q C h pnt m T F L M
  tunes (N) : m ≤ N → ∃ px, TruePixel q M N px ∧ Q ⟨A, J, F, px⟩

variable [Stabilizers K]

structure Workshop (Q : Pitch.Geo → Prop) (S : Song K) (q : LieQuotient K)
    (g : Nat.Primes → Prop) (h : Nat.Primes → K) : Prop where
  sung : Sung S.τ S.M.c S.freq
  heard : Heard S q
  many : ∀ᶠ p in cofinite, g p
  prepare (C : Score S) : ∃ pnt, ∀ᶠ m in atTop, ∀ᶠ T in atTop,
    ∃ (A : Sky) (J : Static) (F : Surface A J) (L : Climate J) (M : Mirror K A),
      Prepared Q q g h C pnt m T F L M

namespace Workshop

variable {Q : Pitch.Geo → Prop} {q : LieQuotient K}
    {g : Nat.Primes → Prop} {h : Nat.Primes → K}
    {C : Score S} (W : Workshop Q S q g h)

include W

variable [Gateway]

lemma supply (hc : C.pos = .high) (hd : C.D = S.H) :
    ∃ U : Tour C, U.mission.Supply ∧ U.h = h ∧ U.good = g := by
  obtain ⟨pnt, hm⟩ := W.prepare C
  obtain ⟨m, ht⟩ := hm.exists
  obtain ⟨T₀, ht⟩ := eventually_atTop.1 ht
  obtain ⟨_, _, _, _, _, hp⟩ := ht T₀ le_rfl
  have met := hp.session.meter
  obtain ⟨U, rfl, rfl, rfl, ha, hall⟩ := Tour.choose C hc hd h g pnt m T₀
  obtain ⟨k, hk, het⟩ := Gateway.tiles U.mission S.n m met.huge W.sung.pos met.n met.r
  have both (t) : ∀ᶠ T in atTop, ∃ Y : Stage U.mission, Y.Available t (precision T) ∧
      Y.Mesh (precision T) ∧ Y.DeepKit k T ∧ Y.PackKit k T := by
    filter_upwards [eventually_ge_atTop T₀, het] with T hT hk
    obtain ⟨_, _, _, _, _, hp'⟩ := ht T hT
    obtain ⟨_, _, hav, hm, hg⟩ := U.offer t W.sung hp'.good hp'.session (ha T)
    exact ⟨_, hav, hm, hk _ hp'.ready hp'.good hg⟩
  refine ⟨U, ⟨W.many, ?_, fun t => ⟨k, hk, ?_⟩, fun t => ⟨k, hk, ?_⟩⟩, rfl, rfl⟩
  · intro t R hR
    obtain ⟨T, hT, hR⟩ := hall R hR
    obtain ⟨_, _, _, _, _, hp'⟩ := ht T hT
    obtain ⟨_, _, hav, hm, -⟩ := U.offer t W.sung hp'.good hp'.session hR
    exact ⟨_, hav, hm⟩
  · filter_upwards [both t] with T h
    obtain ⟨_, h1, -, h2, -⟩ := h
    exact ⟨_, h1, h2⟩
  · filter_upwards [both t] with T h
    obtain ⟨_, h1, h2, -, h3⟩ := h
    exact ⟨_, h1, h2, h3⟩

theorem heights (ht : Heights) (d : ℕ) (hw : ∀ i, |S.freq i| ≤ d) :
    Nonempty (HeightPack S.τ d g h) := by
  obtain ⟨V⟩ : Nonempty (Outline S.τ S.H) := inferInstance
  obtain ⟨O⟩ := W.sung.chime.span _ le_rfl V
  let C : Score S := ⟨d, hw, .high, S.H, le_rfl, V, O⟩
  obtain ⟨U, hs, rfl, rfl⟩ := W.supply (C := C) rfl rfl
  exact ht _ _ _ hs (U.traces W.sung)

/-- All support needed in an armed scene for the chamber broadcast. -/
structure Studio (Q : Pitch.Geo → Prop) (q : LieQuotient K)
    (g : Nat.Primes → Prop) (h : Nat.Primes → K)
    (C : Score S) (k N : ℕ)
    (x : Pitch.Geo) (L : Climate x.S) (M : Mirror K x.K) : Prop where
  kind : Q x
  sound : x.F.Sound
  good (p) : g p → x.K.good p
  climate : L.Valid
  pixel : TruePixel q M N x.C
  reflects : M.Reflects S h
  armed : Armed x.F L (M.ray C .low) (M.ray C .high) k ((N : ℝ)^83)

theorem studio (hc : C.pos = .low) (hd : C.D = ⊤) :
    ∃ k, 0 < k ∧ ∀ᶠ N in atTop,
      ∃ x L M, Studio Q q g h C k N x L M := by
  obtain ⟨pnt, hm⟩ := W.prepare C
  obtain ⟨m, ht⟩ := hm.exists
  obtain ⟨T, _, _, _, _, _, hp⟩ := ht.exists
  have met := hp.session.meter
  obtain ⟨k, hk, het⟩ := Gateway.arm S.n C.r m met.huge W.sung.pos met.n met.r
  have tend : Tendsto (fun N : ℕ => (N : ℝ)^83) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  refine ⟨k, hk, ?_⟩
  filter_upwards [tend.eventually het, (tend.const_mul_atTop (by norm_num : (0 : ℝ)<4)).eventually ht,
    eventually_ge_atTop m] with N hw he hn
  obtain ⟨A, J, F, L, M, hp'⟩ := he
  obtain ⟨f, h1, h2, h3⟩ := hp'.session.both hc hd
  obtain ⟨px, hpx, hq⟩ := hp'.tunes N hn
  exact ⟨⟨A, J, F, px⟩, L, M, hq, hp'.ready.sound, hp'.good, hp'.ready.climate, hpx, hp'.session.reflects,
    hw F L _ _ hp'.ready f h1 h2 h3⟩

end Workshop

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

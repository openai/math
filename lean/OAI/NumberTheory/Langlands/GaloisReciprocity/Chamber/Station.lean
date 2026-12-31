module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tone
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Strikes
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SoftGaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.CloseOps
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Chamber station

An operating player together with a thermal normalization and a (muted)
pressure stop. May strike up or down at a slot. On the designated range
this has infinitesimal defect drop, with a useful bill estimate on row
strikes. See `Reprises`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Analysis.Langlands
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E]

structure Season (m : Modem E) where
  n : ℕ
  S : Set Nat.Primes
  c : Nat.Primes → ℤ → m.R
  pos : 0 < n
  cof : S ∈ cofinite

structure Station (m : Modem E) (s : Scale) where
  g : Geo
  f : Player m g s
  T : Thermal g.S
  a : (f.organ T).Stop

namespace Station
variable {m : Modem E} {s : Scale} (r : Station m s)

abbrev o := r.f.organ r.T
abbrev d : r.g.S.Flag (m.pack s).Solo := r.o.d
abbrev p : Port (m.foyer s) r.a.A := r.a.p
abbrev low (b) := r.g.low r.a.y b

structure Valid (p : Season m) : Prop where
  play : r.f.Valid p.n p.S p.c
  sound : r.g.F.Sound
  good : ∀ q ∈ p.S, r.g.K.good q
  bound : r.T.Bound
  rate : r.T.rate = 1 / m.size s
  organ : r.o.Sound s p.S
  muted : r.a.Muted s
  size : s.M ^ 99 ≤ m.size s
  big : 1024 ≤ s.M
  span : p.n + 2 ≤ s.m

variable (q : Side)

def strike (q : Side) (i : r.g.Addr) : Tambour.Kick r.a.A (m.pack s).Solo :=
  match q with
  | .low => pluck r.p (r.f.row i)
  | .high => tap r.p (r.f.col i)

abbrev drum := r.T.drum r.d q

def bill (b : Box) := (r.drum q).bill (r.low b) (r.strike q)
def dim (b : Box) := (r.drum q).dim (r.low b) (r.strike q)

lemma opp (i) : (r.drum q).Opp (r.strike q i) := by
  cases q
  · exact r.T.drum_pluck r.d r.p _
  · exact r.T.drum_tap r.d r.p _

variable {r} {P : Season m}

namespace Valid
variable (v : r.Valid P)
include v

lemma mass : r.T.mass (m.pack s).Solo = 1 := m.mass_solo s r.T v.rate

lemma drum : (r.drum q).Good :=
  r.T.drum_good r.d q v.mass v.organ.restore

lemma mp : 1 ≤ s.M := (by norm_num : (1:ℝ) ≤ 1024).trans v.big

lemma low_sound (b) : (r.low b).Sound :=
  r.g.scene_sound v.sound.toSlotLaw _

lemma low_rank (b) : (r.low b).rank = 1 :=
  (v.sound.slot_rank _).mpr (box_mass_pos ..)

lemma noise {a : ℝ} {k l : ℕ} (h : k + 1 + l*2 ≤ 99)
    (ha : a^2 ≤ 4*r.T.rate*s.M^k) :
    a ≤ 1/s.M^l := by
  have m0 : 0 < s.M := lt_of_lt_of_le zero_lt_one v.mp
  apply le_of_sq_le_sq _ (by positivity)
  apply ha.trans
  rw [v.rate, mul_one_div, div_mul_eq_mul_div, div_pow, one_pow,
    div_le_div_iff₀ (m.size_pos s) (by positivity), one_mul]
  calc
    _ ≤ s.M * s.M^k * (s.M^l)^2 := by gcongr; linarith [v.big]
    _ = s.M ^ (k + 1 + l*2) := by rw [pow_add, pow_succ' _ k, pow_mul]
    _ ≤ _ := (pow_le_pow_right₀ v.mp h).trans v.size

end Valid

variable (r P)

structure Reprise : Prop where
  dim {b q} : s.Mid b → s.d ≤ b.band.len → r.dim q b ≤ (4*P.n + 3) / s.M
  bill {b} : s.Mid b → s.d ≤ b.band.len → r.bill .low b ≤ s.M ^ 57

end Station

variable {I : Type} {U : UFrame I}

structure Network (m : Modem E) (s : Frame U) where
  season : Season m
  r : ∀ i, Station m (s i)

namespace Network
variable {m : Modem E} {s : Frame U} (z : Network m s)

abbrev n := z.season.n
abbrev S := z.season.S
abbrev c := z.season.c
abbrev g (i) := (z.r i).g
abbrev y (i) := (z.r i).a.y

structure Valid : Prop where
  valid : ∀ᶠ i in U.f, (z.r i).Valid z.season
  nesting : ∀ᶠ i in U.f, (z.g i).Nesting
  budget : s.Budget z.g
  ground : s.Grounded z.g z.y

def Reprises := ∀ᶠ i in U.f, (z.r i).Reprise z.season

end Network

class Recurrence : Prop where
  hit {E : Type} [Field E] [NumberField E] {m : Modem E}
      {I : Type} {U : UFrame I} {s : Frame U} {z : Network m s} :
    z.Valid → z.Reprises

variable {s : Frame U}
section
variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
variable {x y : ∀ i, Score2 (L i)}

lemma tame_add (a : s.Tame x) (b : s.Tame y) : s.Tame (fun i => x i + y i) := by
  obtain ⟨u,mu,X,rx,cx⟩ := a
  obtain ⟨v,mv,Y,ry,cy⟩ := b
  refine ⟨fun i => u i + v i, mu.add mv, fun i => X i + Y i, ?_,
    Frame.Close.add (x := x) (y := y) (z := X) (w := Y) cx cy⟩
  filter_upwards [rx,ry] with i hx hy
  rw [neg_add]
  exact inRange_add hx hy

def woven (s : Frame U) i := (s i).M * (s i).M ^ 250

lemma woven_mod (s : Frame U) : Moderate s.M (U.cls (woven s)) := by
  growth unfold [Frame.M,woven] [s.huge]

lemma soft_hum (h : ∀ᶠ i in U.f, ∃ v ≤ (s i).M ^ 500, Hum (x i) v) :
    s.Soft (woven s) x := by
  refine s.soft_gaussian (r := fun i => (s i).M^250) (by growth [s.huge])
    (by growth unfold [Frame.M] [s.huge]) ?_
  filter_upwards [h] with i ⟨v,t,g⟩
  exact ⟨_,g.law,by rwa [Real.coe_toNNReal _ g.nonneg, ← pow_mul]⟩

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

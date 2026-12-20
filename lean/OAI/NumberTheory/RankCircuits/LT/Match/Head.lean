module
public import OAI.NumberTheory.RankCircuits.LT.Match.Panel
public import OAI.NumberTheory.RankCircuits.LT.Arch.Law

/-! Good gate factors: quiet commutant, selfadjoint, away-local, with known response on marked systems. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Side
variable (P : Side m K)

structure Gate (A : Parcel K) (r : ℂ) : Prop where
  away : A.Local P.e.away
  self : star A = A
  comm {X} : Quiet S X → Commute A X
  note {f l} : Plays f l → P.Mark l → Note f A r

namespace Gate
variable {P} {A B : Parcel K} {r s : ℂ}

lemma quiet (a : P.Gate A r) : Quiet S A :=
  fun _ h => a.comm h.quiet

lemma one : P.Gate 1 1 where
  away := .one _
  self := star_one _
  comm _ := .one_left _
  note h _ := .one h.cont

lemma mul (a : P.Gate A r) (b : P.Gate B s) : P.Gate (A*B) (r*s) where
  away := a.away.mul b.away
  self := by rw [star_mul, a.self, b.self, (a.comm b.quiet).eq]
  comm h := (a.comm h).mul_left (b.comm h)
  note h e := (a.note h e).mul (b.note h e)

lemma pow (a : P.Gate A r) (n : ℕ) : P.Gate (A^n) (r^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a

lemma smul (a : P.Gate A r) (c : ℝ) : P.Gate ((c:ℂ) • A) ((c:ℂ) * r) where
  away := a.away.smul _
  self := by simp [a.self]
  comm h := (a.comm h).smul_left _
  note h e := (a.note h e).smul _

lemma sum {ι : Type*} [Fintype ι] {u : ι → Parcel K} {v : ι → ℂ}
    (h : ∀ i, P.Gate (u i) (v i)) :
    P.Gate (∑ i, u i) (∑ i, v i) where
  away := .sum fun i _ => (h i).away
  self := by rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (h i).self
  comm k := .sum_left _ _ _ fun i _ => (h i).comm k
  note k e := .sum k.cont fun i _ => (h i).note k e

lemma list {ι : Type*} {u : ι → Parcel K} (h : ∀ i, P.Gate (u i) 1) (l : List ι) :
    P.Gate (l.map u).prod 1 := by
  induction l with
  | nil => exact one
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons, ← one_mul (1 : ℂ)]
    exact (h i).mul ih

end Gate

lemma gate_knob (v : Spot K none) (h : Knob) : P.Gate (h.ade v) 1 where
  away := (knob_local v h).mono (P.e.sub_away (P.e.arch v))
  self := h.star_ade v
  comm k := (k (.sky v h)).symm
  note k e := (e.knob v h) ▸ (k.knob v h)

lemma plain_away {j} (hj : m.plain j) : P.dest j ≠ P.e :=
  fun e => m.dark ((P.only e) ▸ hj)

open Arch.Chimes

lemma gate_beat {j} (hj : m.plain j) :
    P.Gate (beat (P.dest j).v) (m.freq j) where
  away :=
    let h := (P.dest j).v.T_local.mono (P.e.sub_away (Key.sep (P.plain_away hj)))
    (h.add h.star).smul _
  self := by simp [beat, add_comm]
  comm k :=
    ((k (.fin .t (P.dest j))).add_right (k (.fin .adj (P.dest j)))).symm.smul_left _
  note {f l} a h := by
    let v := (P.dest j).v
    have n : Note f v.T (m.freq j) := h.tone hj ▸ a.tone _
    have s : Note f (star v.T) (m.freq j) := by
      rw [v.star_T, Spot.Z, star_point, ← map_inv]
      have c := a.center v.P⁻¹
      have e : l.center v.P⁻¹ = 1 := by
        have k := h.root.plain hj
        calc
          _ = l.center (v.P * v.P⁻¹) := by rw [map_mul, k, one_mul]
          _ = 1 := by simp
      rw [e] at c
      simpa only [one_mul] using c.mul n
    have b := (n.add s).smul (2:ℂ)⁻¹
    rwa [← two_mul, inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)] at b

def chime (b : Arch.Chimes (Spot E none)) (j : Key E S) : Parcel K :=
  b.total P.arch (P.dest j).v

lemma gate_chime {j} (hj : m.plain j) (freq : m.freq j = -2) (b) :
    P.Gate (P.chime b j) b.response := by
  have g := P.gate_beat hj
  rw [freq] at g
  refine Gate.sum fun i => Gate.smul ?_ (b.coeff i)
  conv_rhs => rw [← mul_one ((-2 : ℂ)^b.exponent i)]
  exact (g.pow _).mul (Gate.list (fun _ => P.gate_knob ..) _)

end Side

end OAI.NumberTheory.RankCircuits.LT.Match

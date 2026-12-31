module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpan
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Triptych

/-!
# The scalar-maneuver band in a read interval
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  (t : S.clock.Color) (j : S.clock.Panel)

abbrev striker (side : Bool) := S.dial t (some (.inr (j, side)))

lemma striker_color (side) : (striker t j side).color = t := rfl

lemma striker_target (side) :
    (striker t j side).power j = S.extraExp ∧
    (striker t j side).extra j = S.clock.extraTime t j side := by
  constructor <;> exact ite_eq_left rfl

lemma striker_rest {i} (h : i ≠ j) (side) :
    (striker t j side).power i = 0 := ite_eq_right (Ne.symm h)

namespace QuakeShape

variable (a : S.QuakeShape) (p : Nat.Primes) (s : Bool) (b : Option S.clock.Aux)
  (i : Fin (a.pairs s b))

def bandSplit (t : S.clock.Color) : Triptych (a.Horizon s b) where
  index := .inl (i,true)
  lo := S.clock.extraTime t (a.panel s b i) false
  hi := S.clock.extraTime t (a.panel s b i) true

def spur : S.Tooth b :=
  match b, i with
  | none, i => ((a.arr s).legEquiv i, 2)
  | some _, _ => false

local notation "spur_i" => a.spur s b i

lemma spur_panel : (spur_i).panel = a.panel s b i := by cases b <;> rfl
lemma spur_jump : (spur_i).jump = none := by cases b <;> rfl

lemma eq_spur (v : S.Tooth b) (hp : v.panel = a.panel s b i) (h : v.jump = none) :
    v = spur_i := by
  cases b with
  | none =>
    obtain ⟨j,(k : Fin 3)⟩ := v
    obtain rfl : j = (a.arr s).legEquiv i := Sum.inl.inj hp
    fin_cases k
    · cases h
    · cases h
    · rfl
  | some _ =>
    cases v
    · rfl
    · cases h

lemma upper_le_hi (t : S.clock.Color) (ht : S.clock.Basic t) :
    S.clock.upper t (a.jumpLo s b i) ≤ t (a.jumpHi s b i) := by
  cases b with
  | none =>
    exact (ht.mono (.inl ((a.arr s).legEquiv i))
      (by exact (show (2 : Fin 5) < 3 from by decide))).le
  | some _ => exact le_rfl

lemma good_bandSplit {t} (ht : S.clock.Basic t) :
    (a.bandSplit s b i t).Good (a.slab p s t) := by
  have h := ClockData.extraTime_chain (i := a.panel s b i) (a.lo_pos s b ht i)
  constructor
  · change (a.round p s t b).left i.castSucc ≤ _
    erw [round, Round.ofPairs_left]; exact h.1.le
  · exact h.2.1.le
  · exact h.2.2.1.le.trans (a.upper_le_hi s b i t ht)

lemma swing_striker (t : S.clock.Color) (u : ℝ) :
    let j := a.panel s b i
    let r := a.bandSplit s b i t
    (striker t j true).swing b p u - (striker t j false).swing b p u =
      S.extraExp * (after p r.hi u - after p r.lo u) := by
  dsimp only
  rw [Dial.swing,Dial.swing,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem spur_i (Finset.mem_univ _) ]
  · simp only [Dial.mult,Dial.time,spur_jump,spur_panel, Option.elim_none,
      (striker_target ..).1,(striker_target ..).2]
    rw [← mul_sub, sub_sub_sub_cancel_right]
    rfl
  · intro v _ hv
    simp only [Dial.mult,Dial.time,striker_color]
    cases h : v.jump with
    | some _ => simp
    | none =>
      have : v.panel ≠ a.panel s b i := fun e ↦ hv (a.eq_spur s b i v e h)
      simp [striker_rest _ _ this]

lemma swing_band {t} (ht : S.clock.Basic t) (hw : Slab.Cover p (a.slab p s t (b := b)))
    {u k j} (h : ((a.bandSplit s b i t).split (a.slab p s t) j).Hit p k u) :
    let q := a.panel s b i
    (striker t q true).swing b p u - (striker t q false).swing b p u =
      if j = .inr true then (S.extraExp : ℤ) else 0 := by
  have cov := (a.good_bandSplit p s b i ht).cover hw
  dsimp only
  rw [swing_striker]
  rcases eq_or_ne j (.inr true) with rfl|hne
  · rw [ite_eq_left rfl]
    exact (by
      obtain ⟨h₁,h₂⟩ := cov.hits_after h
      change after p (a.bandSplit s b i t).lo u = k at h₁
      change after p (a.bandSplit s b i t).hi u = k+1 at h₂
      rw [h₁,h₂]; ring)
  · have := cov.miss h hne.symm
    change after p (a.bandSplit s b i t).lo u = after p (a.bandSplit s b i t).hi u at this
    rw [ite_eq_right hne, this, sub_self, mul_zero]

end QuakeShape
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

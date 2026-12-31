module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Micro.RecutBands

/-!
# Pools of worker rows

Allocate unit intervals of recuts. This is a way to offer the
required axial prices on a whole set of coordinates simultaneously.
Each row in the pool keeps its exact physical rate; solve for the
relative width of the heating band, separately per needed axis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open Real Finset FieldSetup

section
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

def vote (h : Chassis c) (x : Chip) (m : Micro) (k : m.Leaf)
    (r : h.Row m k) : ℝ :=
  h.wt x m k r * x.leafAmp m k

lemma vote_pos (h : Chassis c) (x : Chip) (m : Micro) (k : m.Leaf)
    (r : h.Row m k) : 0 < vote h x m k r := by unfold vote; positivity

variable (h : Chassis c) (m : Micro) (w : m.Worker) (i : c.Osc)

def place : m.Recut ↪ h.Row m (some w) :=
  ⟨fun j => (none, c.reads i.1, j),fun _ _ e => congrArg (fun r => r.2.2) e⟩

def tab := Fintype.equivFin _ i

def pool : Finset (h.Row m (some w)) :=
  (m.recutBand (tab i)).map (place h m w i)

variable {h m w i} {r : h.Row m (some w)}

private lemma tab_bounds (hr : r ∈ pool h m w i) :
    h.shift m (some w) r ∈ Set.Ico ((tab i).val : ℝ) ((tab i).val+1) := by
  obtain ⟨_,hj,rfl⟩ := mem_map.mp hr
  exact m.mem_recutBand.mp hj

lemma pool_unique {i'} (hr : r ∈ pool h m w i)
    (hr' : r ∈ pool h m w i') : i = i' := by
  obtain ⟨hl,hu⟩ := tab_bounds hr
  obtain ⟨hl',hu'⟩ := tab_bounds hr'
  have h₁ : (tab i).val < (tab i').val + 1 := by exact_mod_cast hl.trans_lt hu'
  have h₂ : (tab i').val < (tab i).val + 1 := by exact_mod_cast hl'.trans_lt hu
  exact (Fintype.equivFin _).injective (show tab i = tab i' by omega)

lemma pool_shift (hr : r ∈ pool h m w i) :
    h.shift m (some w) r ∈ Set.Icc (0:ℝ) (Fintype.card c.Osc) := by
  obtain ⟨hl,hu⟩ := tab_bounds hr
  exact ⟨(by positivity : (0:ℝ) ≤ (tab i).val).trans hl,
    hu.le.trans (by exact_mod_cast (tab i).isLt)⟩

lemma pool_slot (hr : r ∈ pool h m w i) :
    h.summand m (some w) r = c.reads i.1 ∧ h.variant m (some w) r = none := by
  obtain ⟨_,_,rfl⟩ := mem_map.mp hr
  exact ⟨rfl,rfl⟩

variable (h) (t : c.Color) (x : Chip) (m w i)

def baseVote (x : Chip) (t : c.Color) (r : h.Row m (some w)) :=
  vote h x m (some w) r * (clock c t i * exp (-h.shift m (some w) r))

def taps (x : Chip) (t : c.Color) :=
  ∑ r ∈ pool h m w i, baseVote h m w i x t r

private lemma taps_lower {B}
    (hc : Cutter h x m) (ht : Ticking c B t) (hb : 0 < B) :
    x.width * share c w.1 *
      exp (-(Fintype.card c.Osc + 4 : ℝ)) * B⁻¹ ≤ taps h m w i x t := by
  have we : x.width * share c w.1 ≤ c.variantWidth x m w := by
    rw [share,ClockData.variantWidth,← mul_div_assoc]
    gcongr
    exact Cutter.inv_le_frac m w
  have lt := (tab i).isLt
  have mp : exp (-(Fintype.card c.Osc + 4 : ℝ)) ≤
      ∑ j ∈ m.recutBand (tab i), m.prob j.1 := by
    apply le_trans _ (m.le_recutBand (lt_of_lt_of_le lt hc.enough))
    have : ((tab i).val : ℝ) < Fintype.card c.Osc := by exact_mod_cast lt
    gcongr
    linarith
  calc
    _ ≤ c.variantWidth x m w * (∑ j ∈ m.recutBand (tab i), m.prob j.1) * clock c t i :=
      mul_le_mul (mul_le_mul we mp (exp_pos _).le (by positivity))
        (ht i).1 (by positivity)
        (mul_nonneg (by positivity) ((exp_pos _).le.trans mp))
    _ ≤ _ := by
      rw [mul_sum,sum_mul,taps,pool,sum_map]
      refine sum_le_sum fun j _ => ?_
      rw [← c.workerW_width]
      change _ ≤ m.wt (c.workerW x m w j.1) * m.workerAmp * (clock c t i * exp (-j.1))
      rw [mul_comm (clock _ _ _), ← mul_assoc]
      have := clock_pos c t i
      gcongr
      exact m.le_wt (by positivity)

end

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

namespace Show

abbrev hand (m : Micro) (k : Fin m.trunc) : m.Worker := (k,false)
abbrev leaf (m : Micro) (k : Fin m.trunc) : m.Leaf := some (hand m k)

/-- Allocate a linear charge to rows (before applying their vote).
Only use workers on the ordinary worker leaf. -/
def RadialTax (A : Show q s t m u) (k : Fin m.trunc) (r : S.chassis.Row m (leaf m k))
    (tax : (S.clock.Osc → ℝ) → ℝ) : Prop :=
  tax = 0 ∨ ∃ i, A.Owned i ∧ r ∈ pool S.chassis m (hand m k) i ∧
    ∃ w ∈ Set.Ioc 0 (spread A.B A.g A.width), ∀ d,
      tax d = (A.band i (S.chassis.shift m (leaf m k) r) w).width * d i

lemma allocate (A : Show q s t m u) {x : Chip} (hc : Cutter S.chassis x m)
    (k : Fin m.trunc) (slope : S.clock.Osc → ℝ)
    (hs : ∀ i, slope i ∈ Set.Icc 0 (capacity S.clock A.B A.g A.width x k))
    (ho : ∀ i, slope i ≠ 0 → A.Owned i) :
    ∃ tax : S.chassis.Row m (leaf m k) → (S.clock.Osc → ℝ) → ℝ,
       (∀ r, A.RadialTax k r (tax r)) ∧
      ∀ d, ∑ r, vote S.chassis x m (leaf m k) r * tax r d = slope ⬝ᵥ d := by
  classical
  let amt i := taps S.chassis m (hand m k) i x t
  let w i := slope i / amt i
  let edge i r := clock S.clock t i * exp (-S.chassis.shift m (leaf m k) r)
  let pool' i := pool S.chassis m (hand m k) i
  have al i := taps_lower _ _ (hand m k) i _ _ hc A.ht A.hb.pos
  have ab (i) : 0 < amt i := by
    refine lt_of_lt_of_le ?_ (al i)
    have := share_pos S.clock (hand m k).1
    have := A.hb.pos
    positivity
  refine ⟨fun r d => ∑ i, if r ∈ pool' i then edge i r * w i * d i else 0,?_,?_⟩
  · intro r
    by_cases h : ∃ i, r ∈ pool' i ∧ slope i ≠ 0
    · obtain ⟨i,hi,si⟩ := h
      have wh : w i ≤ spread A.B A.g A.width := by
        dsimp only [w]
        rw [div_le_iff₀' (ab i)]
        exact (hs i).2.trans (mul_le_mul_of_nonneg_right (al i)
          (spread_pos A.hb.pos A.hg.pos A.hw.pos).le)
      refine .inr ⟨i,ho i si,hi,w i,⟨div_pos ((hs i).1.lt_of_ne si.symm) (ab i),wh⟩,fun d => ?_⟩
      dsimp only
      rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi,request_width,request_lo]
      exact fun _ _ hn => ite_eq_right (fun h' => hn (pool_unique h' hi))
    · left
      funext d
      refine sum_eq_zero fun i _ => ?_
      split
      · next hi =>
          have : slope i = 0 := by_contra fun si => h ⟨i,hi,si⟩
          simp [w,this]
      · rfl
  · intro d
    simp_rw [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have e : amt i * w i = slope i := mul_div_cancel₀ _ (ab i).ne'
    rw [← e]
    dsimp only [amt]
    rw [taps,sum_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by rw [← mul_assoc, ← mul_assoc]; rfl

end Show
end OAI.NumberTheory.Langlands.LatticeModifications.Pin

module

public import OAI.NumberTheory.RankCircuits.Virtual.Prices
public import OAI.NumberTheory.RankCircuits.Virtual.Bit

/-!
# Arena: the spectral interface from engines
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : Config.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : Config S K α} {d : Config S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

namespace Pool
variable (P : Pool C v) [Finite α] [Nonempty α]

lemma add_test (hc : Valid c ts)
    {t : Test S (Cp p) α} (ht : t.Held c)
    (a b : ℝ) (ok : Accept t a b) (near : Near (worst v c ts) t a b) :
    P.price c (ts + {t}) ≤ P.price c ts + fee t.F t.U a b :=
  P.le_fee (valid_test hc ht) hc (fun E => quote_test E (intV v) hc ht ok near)

lemma add_sensor (hc : Valid c ts)
    (z : Sensor K α) {x} (hx : Interior z x) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (worst v c ts x) (readWord S v z) F (z.lo x) (z.hi x) (z.tent x)) :
    P.price (c + Config.sensor z) ts = P.price c ts := by
  obtain ⟨t,j⟩ := implement v ts
  apply P.eq_tape (valid_add hc (Config.good_sensor.mpr hx.size.le)) hc j j
  intro E
  have model := j.theory (W:=j.site E hc) (intV v) le_rfl hc
  apply World.install_sensor (W:=j.site E hc) (F:=F) (intV v) hx hr
  exact fun i l r a h => (model.le x _).trans (hm i l r a h)

lemma add_shift (hc : Valid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : Interior z x) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) (hy : Interior (slide z d) x) :
    P.price (c + Config.sensor (slide z d)) ts ≤
      P.price c ts + d * max 0 (Real.log ((slide z d).hi x / (slide z d).lo x)) := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.le_tape (valid_add hc (Config.good_sensor.mpr hy.size.le)) hc j j
    (fun E => World.shift_sensor (W:=j.site E hc) (intV v) hz hx hr hd hy)

lemma bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : Config S K α} {ts}, Valid c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      Quiet F d ε T (worst v c ts x) z →
      P.price (c + Config.record (S.core (x+d)) z) ts ≤ P.price c ts + ε := by
  obtain ⟨T,h⟩ := copy_bit (intV v) F d ε hd he
  refine ⟨T, ?_⟩
  intro α _ _ c ts hc x z hz q
  obtain ⟨t,j⟩ := implement v ts
  apply P.le_tape (valid_add hc Config.good_record) hc j j
  intro E
  have model := j.theory (W:=j.site E hc) (intV v) le_rfl hc
  exact h (j.site E hc) hz (fun i m => (model.le x _).trans (q i m))

def arena : Arena C v where
  cost := P.price
  N c ts := worst v c ts
  compact := compact _ _
  stable := stable _ _
  base := P.base
  prod hc _ _ := P.prod hc
  pull := P.pull
  mono := P.mono
  free := P.free
  convex := P.convex
  move := P.move
  copy := P.copy
  mask_zero := P.mask_zero
  model _ _ _ _ _ := ((worst_theory v _ _).model _).map _
  extend := by
    intro α β _ _ _ _ c ts _ m f _ x w _ d us _
    exact ((worst_theory v _ _).restrict (d:=d) (us:=us) m f).le x w
  transport _ := (worst_theory v _ _).transport
  wall _ := (worst_theory v _ _).wall
  test _ := (worst_theory v _ _).test
  add_test := P.add_test
  sensor _ := (worst_theory v _ _).sensor
  add_sensor := P.add_sensor
  add_shift_sensor := P.add_shift
  copy_bit := P.bit

end Pool

/-- Spectral arena from finite-place chip engines. -/
theorem arena (a : Agree C v) : Nonempty (Arena C v) :=
  (pool a).map Pool.arena

end OAI.NumberTheory.RankCircuits.Virtual

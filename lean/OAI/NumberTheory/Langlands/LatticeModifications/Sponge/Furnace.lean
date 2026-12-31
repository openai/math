module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Rainbow
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Strike
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Flint
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-! Trading fixed gate estimates for a Bonfire. No uniformity of partitions
over X widths needed. Y width is fixed before taking X arbitrarily far out. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply ArithmeticShtukas Choreo Iris Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {t : Terrain l (fun _ => a)} {g : Tune l a} {d : Dealer S}

variable {I : Type} {M : Machine I} {P : Lamps M} {s : PIT.Station I}
variable [Serre.Available.{0}] {r : Cuisine.Recipe s.U P (Worth.Mask S)}

theorem furnace
    {J : Type} {V : UFrame J} {T : J → Terrain l (fun _ => a)}
    {f : Face} {D : Daylight S} {offset : S.Leg → ℝ}
    (crop : Worth.Mask S → Worth.Mask S)
    (thin : ∀ δ > 0, ∀ Ω : Worth.Mask S, ∀ᶠ π : Finpartition Ω in atBot,
      ∀ z ∈ π.parts, Hill.Narrow δ (crop z))
    (sky : g.Sky D V f T t)
    (cov : d.Coverage)
    (h : Rainbow t g)
    (price : ∀ {X Y x y}, Beat M s {g.pair.x} {g.pair.y} x y 1 1 X Y →
      len _ (Cuisine.meal s.U P Y) =
        S.clock.lenRR 0 (S.clock.bleed (t.sched.paint g.pair.fy (fun i => (y i : ℝ)))) /
          S.clock.vol offset)
    (roast : ∀ {x y z q cost}, Strike d t g x y (crop z) q cost →
      PG s r z {g.pair.x} {g.pair.y} x y q cost) :
    Bonfire s r (g.high 1) (fun z => area S (crop z)) (S.clock.kappa offset g.w) := by
  have σ := sky.order.domain.pos
  have kp := S.clock.kappa_pos 0 (fun i => σ.trans (sky.speed_lower i))
  refine bonfire_of_rainbow sky.fit sky.sub (sky.sound_high zero_lt_one)
    (Choreo.Tune.right_coord sky.pair) h fun H K u pair => ?_
  obtain ⟨b,bg,win⟩ := cover_single (g := g) cov pair.bold σ sky.speed_lower
  have call : CallSign (g.site t) d b H K u :=
    ⟨pair.left,pair.right,pair.here,pair.there,bg,win⟩
  refine ⟨b.k,fun v w hv hw reach left right => ?_⟩
  have gp := gross_pos pair.bold hw
  let q := fun z => S.clock.kappa 0 g.w * area S (crop z) / gateGross S u w
  have bill z : q z * gateGross S u w = S.clock.kappa 0 g.w * area S (crop z) :=
    div_mul_cancel₀ _ gp.ne'
  have nn (z) : 0 ≤ area S (crop z) := MeasureTheory.measureReal_nonneg
  apply banked (q := q) nn (damage_small bg)
  · intro X Y beat z
    have p : len _ (Cuisine.meal s.U P Y) = gateGross S u w / S.clock.vol offset := by
      have e : (fun i : g.pair.fy => ((w • K) i : ℝ)) =
          (w:ℝ) • fun i : g.pair.fy => (K i : ℝ) := by
        ext i
        exact Rat.cast_mul ..
      rw [price beat, e, map_smul, pair.there]
      rfl
    have k := S.clock.kappa_add 0 offset g.w
    rw [zero_add] at k
    rw [p, ← mul_div_assoc, bill, k, div_mul_eq_mul_div]
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ Ω
    filter_upwards [thin δ hδ.1 Ω] with π hp z hz pos
    apply roast
    exact ⟨left,right,pos,div_pos (mul_pos kp pos) gp,
      b,H,K,u,call,δ,hδ,hp _ hz,rfl,v,w,hv,reach,rfl,rfl,bill z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge

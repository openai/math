module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glee.Boa
public import OAI.NumberTheory.Langlands.LatticeModifications.Conference
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Horn
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Richer

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray Anther KH Filter
open scoped _root_.Topology
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]

section

variable {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {t : Terrain l y}
  {M E : WireSys B.N} {e : E.Emb o.sys}
variable {P : Pantry g} {D : Daylight S} {r : Reservoir}
  {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap}

/-!
## Finite ranks exhaust rank excess

Prep a point family, imposing a harmless zero convention. If finite joins
have asymptotically ticket-invariant rank excess, the same is true for any
cleared family R. Use Anther's digest at each ticket test to approximate R in
normalized rank distance, thus approximating its normalized rank excess too.
-/

namespace Moray.Pantry

variable {N : Type} {s : Coffer g N} {ρ : N × Lift → B.Opals S E}

structure Stock (P : Pantry g) (D : Daylight S)
    (K : Set S.clock.Color) (t : Terrain l y) (f : Face) (j : ℕ) (v : S.FanMap)
    (e : E.Emb o.sys) (s : Coffer g N) (ρ : N × Lift → B.Opals S E) : Prop where
  cut : (P.district D v).Cut s
  zero m w : ρ m 0 w = ⊥
  wax {I : Type} {U : UFrame I} {d : Deck U} {u : Face} :
    Berth t f u d →
      ∀ {x b A n}, Tier d f 0 x A n → XP.Live f (P.rate D K) x b → 0 < b →
        ∀ m, WaxYears d (fun _ => t)
          ((s.mint m).fleck (fun _ => t) j) b
          (fun i => (get e (ρ m)) b (glyph d A i))

lemma Gum.draw (h : P.Gum D K t f j v e) :
    P.PointDraw D K t f j v e := by
  obtain ⟨N,_,s,ρ,cut,wax⟩ := h
  exact ⟨N,‹_›,s,ρ,cut,by
    intro I U d u age x b A n tier
    exact wax age (tier_down tier (Nat.zero_le _))⟩

lemma Gum.stock (h : P.Gum D K t f j v e) :
    ∃ (N : Type) (s : Coffer g N) (ρ : N × Lift → B.Opals S E),
      P.Stock D K t f j v e s ρ := by
  obtain ⟨N,_,s,ρ,cut,wax⟩ := h
  let k : N × Lift → B.Opals S E :=
    fun m b w => if b = 0 then ⊥ else ρ m b w
  refine ⟨N,s,k,cut,fun m w => ite_eq_left rfl,?_⟩
  intro I U d u age x b A n tier live pos m
  change WaxYears _ _ _ _ (fun i => e (k m b _))
  simp only [k,ite_eq_right pos.ne']
  exact wax age tier live pos m

end Moray.Pantry

namespace Galaxy

def collect {L : Type}
    (ρ : L → B.Opals S E) (p : Finset L) : B.Opals S E :=
  fun b w => p.sup fun m => ρ m b w

omit [GenericKit] [VelocityKit] in
lemma pass {C : Ac} [Tensor C] {X : C} {U V : WireSys C}
    (emb : U.Emb V) {L : Type} (p : Finset L) (k : L → U.pred X) :
    emb (p.sup k) = p.sup fun m => emb (k m) := by
  classical
  induction p using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, emb.app_bot]
  | insert i p _ ih => rw [Finset.sup_insert, Finset.sup_insert, emb.app_sup, ih]

variable {N : Type} {s : Coffer g N} {ρ : N × Lift → B.Opals S E}

variable (G : Galaxy M E) {R : B.Opals S E}
  (wind : Wind o l D r)
  (ready : P.Clear D r K t f j v (get e R))
  (h : P.Stock D K t f j v e s ρ)

include wind ready h

private lemma approx {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
    (age : Berth t f u d)
    {x b A n} (tier : Tier d f 3 x A n)
    (live : XP.Live f (P.rate D K) x b) (pos : 0 < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p₀ : Finset (N × Lift), ∀ p, p₀ ⊆ p → ∀ᶠ i in U.f,
      |G.duty (collect ρ p) t b (glyph d A i) -
        G.duty R t b (glyph d A i)| < ε := by
  have c : (0 : ℝ) < G.n + 1 := by positivity
  obtain ⟨p₀,hp₀⟩ := wind.digest ready.toGate age (ready.paid age) h.cut tier live pos
    (fun m i => e (ρ m b (glyph d A i)))
    (h.wax age (tier_down tier (Nat.zero_le _)) live pos) _ (div_pos hε c)
  refine ⟨p₀,fun p hp => ?_⟩
  filter_upwards [hp₀ p hp] with i hi
  let w := glyph d A i
  rw [← pass] at hi
  change rdist (e (collect ρ p b w)) (e (R b w)) / _ < _ at hi
  have unit := t.unit_pos B.gears w
  rw [rdist_map, lt_div_iff₀' c, ← mul_div_assoc, div_lt_iff₀ unit] at hi
  unfold duty
  rw [← sub_div, abs_div, abs_of_pos unit, div_lt_iff₀ unit]
  exact (G.abs_tax_sub _ _).trans_lt hi

theorem fair_of_finite {a : ℚ} (le : a ≤ P.rate D K)
    (finite : ∀ p, Fair f a (G.duty (collect ρ p) t)) :
    Fair f a (G.duty R t) := by
  classical
  intro x b live pos I U d A A' m m' under covers tier tier'
  have age : Berth t f f d := ⟨fun _ hx => hx,ready.fits,under,covers⟩
  have full : XP.Live f (P.rate D K) x b :=
    ⟨live.white,live.nonneg,live.le.trans (mul_le_mul_of_nonneg_right le
      (Finset.sum_nonneg fun i _ => live.white.nonneg i))⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨p,hp⟩ := G.approx wind ready h age tier full pos _ h₃
  obtain ⟨q,hq⟩ := G.approx wind ready h age tier' full pos _ h₃
  have valid := finite (p ∪ q) live pos under covers tier tier'
  filter_upwards [hp _ (Finset.subset_union_left (s₂ := q)),
    hq _ (Finset.subset_union_right (s₁ := p)),
    Metric.tendsto_nhds.mp valid _ h₃] with i h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero] at h₃ ⊢
  rw [abs_lt] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end Galaxy

/-!
## Orbit family

To compare rank excess of a finite join, it suffices to compare
ranks of finite joins from the family and its twists.
-/

namespace Galaxy

variable (G : Galaxy M E) {L : Type} (ρ : L → B.Opals S E)

def orbit : Fin G.n × L → B.Opals S E :=
  fun (g,m) b w => G.twirl g (ρ m b w)

def price {p : Nat.Primes} {l : S.Scope p} (t : Terrain l y)
    (R : B.Opals S E) (b : ℚ) (w : Sigils) :=
  rk (R b w) / t.unit B.gears w

omit [GenericKit] [VelocityKit] in
private lemma full (p : Finset L) (b w) :
    G.inc (G.hull (collect ρ p b w)) =
      collect (G.orbit ρ) (Finset.univ ×ˢ p) b w := by
  rw [G.inc_hull]
  unfold collect
  simp only [pass, Finset.sup_product_left]
  rfl

omit [GenericKit] [VelocityKit] in
private lemma same (p : Finset L) {g} (hg : G.twirl g = .id E) (b w) :
    collect ρ p b w =
      collect (G.orbit ρ) ({g} ×ˢ p) b w := by
  unfold collect
  rw [Finset.sup_product_left, Finset.sup_singleton]
  simp only [orbit,hg]
  rfl

omit [VelocityKit] in
theorem fair_of_orbit {a : ℚ}
    (fair : ∀ q, Fair f a (price t (collect (G.orbit ρ) q)))
    (p) : Fair f a (G.duty (collect ρ p) t) := by
  obtain ⟨g,hg⟩ := G.whole
  have showDuty :
      G.duty (collect ρ p) t = fun b w =>
        price t (collect (G.orbit ρ) (Finset.univ ×ˢ p)) b w -
          price t (collect (G.orbit ρ) ({g} ×ˢ p)) b w := by
    funext b w
    rw [duty,tax,price,price,← G.full,← G.same ρ p hg,G.inc.rk_app,sub_div]
  rw [showDuty]
  intro x b live pos I U d A A' m m' under covers tier tier'
  have H := (fair (Finset.univ ×ˢ p) live pos under covers tier tier').sub
    (fair ({g} ×ˢ p) live pos under covers tier tier')
  rw [sub_zero] at H
  exact H.congr' (Eventually.of_forall fun _ => sub_sub_sub_comm ..)

end Galaxy

/-!
## Descent by rank excess

The hull costs a rank excess over R. If this excess (relative to terrain scale)
is asymptotically invariant between qualifying tickets of the same width, we
can descend R based on sufficiently many spot checks. First verify that this
excess is an appropriate proxy for distance from the smaller coefficient
system; then invoke Anther's single-receipt criterion.
-/

namespace Galaxy
variable (G : Galaxy M E) {R : B.Opals S E}

omit [VelocityKit] in
lemma honest :
    Honest t (e.comp G.inc) (get e R) (G.duty R t) := by
  constructor
  · intro ε pos
    have p : (0 : ℝ) < G.n + 1 := by positivity
    refine ⟨_,div_pos pos p,?_⟩
    intro b w g h
    have unit := t.unit_pos B.gears w
    change rdist (e (G.inc g)) (e _) / _ < _ at h
    rw [rdist_map,rdist_comm,
      lt_div_iff₀' p,← mul_div_assoc,div_lt_iff₀ unit] at h
    exact (div_lt_iff₀ unit).mpr ((G.tax_le (R b w) g).trans_lt h)
  · intro ε pos
    refine ⟨ε,pos,fun b w h => ⟨G.hull (R b w),?_⟩⟩
    change rdist (e _) (e _) / _ < ε
    rw [rdist_map,rdist_comm,G.rdist_tax]
    exact h

lemma descent [M.Attained]
    (wind : Wind o l D r)
    (ready : P.Clear D r K t f j v (get e R))
    {a : ℚ} (ha : 0 < a)
    (fair : Fair f a (G.duty R t))
    {turn : M.Emb o.sys} (eqn : e.comp G.inc = turn)
    (h : Fragrant P D K t f j v turn) :
    P.Clear D r K t f j v ((G.holo R).visit turn) := by
  subst turn
  have smell : Aroma .. := wind.aroma _ ha ready G.honest fair h
  apply G.holo_clear ready
  intro I U d u age x b A n tier live pos
  have near := wind.down ready.toGate smell age (ready.paid age) tier live pos
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,small⟩ := (G.honest (t := t) (e := e) (R := R)).top ε hε
  filter_upwards [near δ hδ] with i hi
  obtain ⟨c,hc⟩ := hi
  rw [Real.dist_eq,sub_zero,duty,abs_of_nonneg
    (div_nonneg (G.tax_nonneg _) (t.unit_pos B.gears _).le)]
  exact small b _ c hc

lemma descend_of_fares [M.Attained]
    (wind : Wind o l D r)
    (gum : P.Gum D K t f j v e)
    (ready : P.Clear D r K t f j v (get e R))
    {turn : M.Emb o.sys} (eqn : e.comp G.inc = turn)
    (smell : Fragrant P D K t f j v turn)
    (fair : ∀ {N : Type} {s : Coffer g N} {ρ : N × Lift → B.Opals S E},
      P.Stock D K t f j v e s ρ →
      ∀ {a : ℚ}, a ∈ Set.Ioo 0 (P.rate D K) → ∀ q,
        Fair f a (price t (collect (G.orbit ρ) q))) :
    P.Clear D r K t f j v ((G.holo R).visit turn) := by
  obtain ⟨a,ap,le⟩ := exists_between (P.rate_pos D K)
  obtain ⟨N,s,ρ,h⟩ := gum.stock
  exact G.descent wind ready ap
    (G.fair_of_finite wind ready h le.le
      (G.fair_of_orbit ρ (fair h ⟨ap,le⟩))) eqn smell

end Galaxy

end

/-!
## Twist the appointment

Pass from M to E and consider several appointments at E with common
request. There is one appointment for each twist, reflecting its twisted
mint credentials to the original ones.
-/

variable [HaveSun] [Wires.ExtensionKit.{0,0}] {W : Palace S}
variable {p : Pulp W} {g : Rise p.l Unit} {E : WireSys W.bg.N}
  {e : E.Emb p.out.sys}
variable {P : Pantry g} {D : Daylight S} {r : Reservoir}
  {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap}

namespace Galaxy
open Legation

variable (G : Galaxy p.seat.sys E) (e) [Diplomatic W]

abbrev appointments :=
  p.conclave ⟨E, (Diplomatic.dress p.toDonor e).1.some⟩ (fun k => e.comp (G.read k))

abbrev twisted k := (G.appointments e).pulp k

variable {e}

lemma viable [Congress W] (h : p.Viable) (comm : e.comp G.inc = p.turn) (k) :
    (G.twisted e k).Viable :=
  h.conclave _ _ G.inc (fun k X c => by
    change e (G.read k (G.inc c)) = _
    rw [G.stayed, ← comm]
    rfl) k

variable {N : Type} {s : Coffer g N} {ρ : N × Lift → W.bg.Opals S E}

lemma twist (k m b w) :
    (G.twisted e k).turn (G.orbit ρ (k,m) b w) = e (ρ m b w) :=
  congrArg _ (G.rotates k (ρ m b w))

omit [Diplomatic W] [VelocityKit] in
private theorem bound : P.rate D K ≤ 8*(P.district D v).rate K := by
  have e : (P.district D v).rate = P.rate D := rfl
  rw [e]
  linarith only [P.rate_pos D K]


omit [Diplomatic W] in
private lemma horn_aux [Serre.Available.{0}] {c : Census} (fuel : Moray.Fuel D r c p.out p.l)
    (fit : Terrain.Fits p.face p.t) (sub : f ⊆ p.face)
    (gate : P.Gate r K p.t f j)
    (h : P.Stock D K p.t f j v e s ρ)
    (m) (R : W.bg.Opals S p.seat.sys)
    (zero : ∀ w, R 0 w = ⊥)
    (eqn : R.visit p.turn = get e (ρ m)) :
    p.Horn D f j (P.rate D K) R := by
  refine ⟨zero,(s.mint m).blot,?_⟩
  intro I U d under covers
  have age : Berth p.t f p.face d := ⟨sub,fit,under,covers⟩
  refine ⟨(s.mint m).fleck (fun _ => p.t) j,rfl,?_,?_⟩
  · exact (gate.campaign fuel age v).morning h.cut (P.rate_pos D K) bound m
  intro x b A n live pos tier
  rw [eqn]
  exact h.wax age tier live pos m

lemma horn [Serre.Available.{0}] {c : Census} (fuel : Moray.Fuel D r c p.out p.l)
    (fit : p.Fits) (sub : f ⊆ p.face)
    (gate : P.Gate r K p.t f j)
    (h : P.Stock D K p.t f j v e s ρ)
    (z : Fin G.n × (N × Lift)) :
    (G.twisted e z.1).Horn D f j (P.rate D K) (G.orbit ρ z) := by
  refine horn_aux (p := G.twisted e z.1) (P := P) (e := e) (g := g)
    fuel fit.fits sub gate h z.2 _ ?_ ?_
  · intro w
    change G.twirl z.1 (ρ z.2 0 w) = _
    rw [h.zero, (G.twirl z.1).app_bot]
  · funext b w
    exact G.twist ..

end Galaxy

end OAI.NumberTheory.Langlands.LatticeModifications

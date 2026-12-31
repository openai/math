module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.MerShift

/-!
# Meromorphic estimates on absolute factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (Q : Osc l.field)

open scoped AtSea

section Gust
local notation "M" => Gauge S.n Unit Q.MF
local notation "W" => Gauge S.n Unit Q.WB

def gust (i : ℕ) : M →* M := Gauge.merF (.refl _) i

def swirl (i : ℕ) : W →* W := Gauge.wbF (.refl _) i

lemma gust_eq (i : ℕ) : gust Q i = Gauge.map (MF.frob ^ i).toRingHom := by
  rw [gust, Gauge.merF, zpow_natCast]

lemma gust_zero (x : M) : gust Q 0 x = x := by
  rw [gust_eq, pow_zero]; rfl

lemma gust_add (i j) (x : M) : gust Q (i+j) x = gust Q i (gust Q j x) := by
  rw [gust_eq, gust_eq, gust_eq, pow_add]; rfl

lemma gust_inc (i) (x : W) : gust Q i (inc Q x) = inc Q (swirl Q i x) :=
  Gauge.merF_ofWB ..

lemma gust_spar (i d) : gust Q i (spar Q d) = spar Q d := by
  rw [gust_eq, spar, map_ballast]; congr 1; ext
  change (MF.frob ^ i) _ = _
  rw [feather_nat, map_natCast]

lemma gust_twist (r : l.Tack) (x : M) :
    gust Q r.twist x = breech (a.sea z Q).frob r x := by
  rw [Tack.twist, breech]; split
  · rw [gust_eq, pow_one]; rfl
  · rw [gust_zero]; rfl

lemma gust_map {Q' : Osc l.field} (f : Q.Hom Q') (i) (x : M) :
    Gauge.map f.mf (gust Q i x) = gust Q' i (Gauge.map f.mf x) := Gauge.map_merF ..

lemma swirl_map {Q' : Osc l.field} (f : Q.Hom Q') (i) (x : W) :
    Gauge.map f.wb (swirl Q i x) = swirl Q' i (Gauge.map f.wb x) := by
  have inj : Function.Injective (inc Q' (E := Unit) (n := S.n)) :=
    Gauge.map_injective MF.ofWB_injective
  apply inj
  rw [← inc_map, ← gust_inc, ← gust_inc, gust_map, inc_map]

lemma gust_clean (i) {x : M} {d} (h : x.Clean d) :
    (gust Q i x).Clean ((p.val:ℝ)^i*d) := by
  rw [← zpow_natCast]
  exact h.merF ..

lemma gust_agrees (i) {x y : M} {d} (h : x.Agrees y d) :
    (gust Q i x).Agrees (gust Q i y) ((p.val:ℝ)^i*d) := by
  have go (x y : M)
      (h : MatFamily.Pole (Gauge.matrix x - Gauge.matrix y) (-d)) :
      MatFamily.Pole (Gauge.matrix (gust Q i x) - Gauge.matrix (gust Q i y))
        (-((p.val:ℝ)^i*d)) := by
    intro e j k
    change ‖(MF.frob ^ (i:ℤ)) (Gauge.matrix x e j k) -
      (MF.frob ^ (i:ℤ)) (Gauge.matrix y e j k)‖ ≤ _
    rw [← map_sub, MF.norm_frob_zpow, zpow_natCast, ← mul_neg, mul_comm _ (-d), Real.exp_mul]
    exact Real.rpow_le_rpow (norm_nonneg _) (h ..) (by positivity)
  exact ⟨go _ _ h.1, by rw [← map_inv, ← map_inv]; exact go _ _ h.2⟩

lemma gust_beat (i) {x y : M} {d} (h : x.Beat y d) :
    (gust Q i x).Beat (gust Q i y) ((p.val:ℝ)^i*d) := by
  constructor
  · rw [← map_inv, ← map_mul]
    simpa only [mul_zero] using (gust_clean Q i h.pole.clean).pole
  · rw [← map_inv, ← map_mul, ← map_one (gust Q i)]
    exact gust_agrees Q i h.small

end Gust

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

variable {n : ℕ} {E A : Type} [NormedCommRing A] {x y : Gauge n E A} {d b : ℝ}

lemma Beat.clean [NormOneClass A] [IsUltrametricDist A] (h : x.Beat y d) (hx : x.Clean b) :
    y.Clean b := by
  simpa using h.pole.clean.mul hx

lemma pole_portions : x.Pole b ↔ ∀ e, (portion e x).Pole b :=
  ⟨fun h e => ⟨fun _ => h.1 e, fun _ => h.2 e⟩,
    fun h => ⟨fun e => (h e).1 (), fun e => (h e).2 ()⟩⟩

lemma clean_portions : x.Clean b ↔ ∀ e, (portion e x).Clean b :=
  ⟨fun h e => ⟨⟨fun _ => h.balanced.1 e, fun _ => h.balanced.2 e⟩,
    pole_portions.mp h.pole e⟩,
    fun h => ⟨⟨fun e => (h e).balanced.1 (), fun e => (h e).balanced.2 ()⟩,
      pole_portions.mpr fun e => (h e).pole⟩⟩

lemma beat_portions : x.Beat y d ↔ ∀ e, (portion e x).Beat (portion e y) d :=
  ⟨fun h e => ⟨pole_portions.mp h.pole e, fun _ => h.small.1 e, fun _ => h.small.2 e⟩,
    fun h => ⟨pole_portions.mpr (fun e => (h e).pole),
      fun e => (h e).small.1 (), fun e => (h e).small.2 ()⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge

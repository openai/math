module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Page

/-!
# Deck groups

The deck transformations act on any page (here we use that the
constants contain the right roots of unity). The group is profinite
but we only need the direct finiteness on each page. Our default deck
group will be `deck (plinth q)`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

def deck (m : ℕ) : Subgroup CX :=
  ((Level.full m).ga.comap (Duo.gaHom cyclC)) ⊓ (Duo.baseHom cyclC).ker

variable {m : ℕ} {a : CX}

lemma mem_deck : a ∈ deck m ↔ a.ga ∈ (Level.full m).ga ∧ a.base = 1 := Iff.rfl

def wind (a : CX) := Function.invFun ig a.ga

namespace Deck

lemma integral (h : a ∈ deck m) : a.ga ∈ Set.range ig :=
  let ⟨_,_,e⟩ := (mem_deck.mp h).1; ⟨_,e⟩

lemma ig_wind (h : a ∈ deck m) : ig (wind a) = a.ga :=
  Function.invFun_eq (integral h)

lemma level (h : a ∈ deck m) : wind a ∈ (Level.full m).ka := by
  rw [← Level.ig_mem_ga, ig_wind h]
  exact (mem_deck.mp h).1

lemma base (h : a ∈ deck m) : a.base = 1 := (mem_deck.mp h).2

lemma det (h : a ∈ deck m) : KA.det (wind a) = 1 := by
  rw [← dpos_ig, ig_wind h, a.eqn, base h, map_one]

lemma in_harbor (h : a ∈ deck m) : a ∈ harbor q :=
  harbor_base (base h)

lemma anti {n} [NeZero n] (d : m ∣ n) : deck n ≤ deck m :=
  fun _ h => mem_deck.mpr
    ⟨Level.ga_mono (Level.full_anti (NeZero.ne n) d) (mem_deck.mp h).1, base h⟩

variable [FiberAPI]

lemma const (h : a ∈ deck m) (c) : a • constX c = constX c := by
  rw [smul_constX, base h]; rfl

lemma fixed [NeZero m] {x} (h : a ∈ deck m) (hx : x ∈ full m) :
    a • x = x := full_fixed hx (mem_deck.mp h).1 (base h)

lemma agree {n} [NeZero n] {b} (ha : a ∈ deck m) (hb : b ∈ deck m)
    (e : KA.res n (wind a) = KA.res n (wind b)) {x} (hx : x ∈ full n) :
    a • x = b • x := by
  rw [← inv_smul_eq_iff, ← mul_smul]
  apply fixed _ hx
  refine mem_deck.mpr ⟨?_, base ((deck m).mul_mem ((deck m).inv_mem hb) ha)⟩
  rw [Duo.mul_ga, Duo.inv_ga, ← ig_wind ha, ← ig_wind hb, ← map_inv, ← map_mul,
    Level.ig_mem_ga, Level.mem_full, map_mul, map_inv, e, inv_mul_cancel]

lemma quiet [NeZero m] {x : X} : Quiet (deck m) x ↔ x ∈ full m :=
  ⟨fun h => full_iff.mpr fun _ g b => h (mem_deck.mpr ⟨g,b⟩),
   fun hx _ h => fixed h hx⟩

end Deck

namespace Page

variable [FiberAPI] (A : Page q)

lemma staysF (m) : Stays (deck m) A.F :=
  fun _ h _ => A.keep (Deck.integral h) (by rw [Deck.base h]; exact fun _ hx => hx)

lemma rollsF (m) : Rolls (deck m) A.F :=
  Rolls.of_code (c := fun a => KA.res A.M (wind a)) (Set.toFinite _)
    (fun _ h _ k e _ hx => Deck.agree h k e (A.level hx))

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber

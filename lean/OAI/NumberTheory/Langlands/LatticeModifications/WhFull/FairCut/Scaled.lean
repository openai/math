module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Catalyst
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Louden

/-!
# Scaled split comparison

Annual claim readings through a tape: upon dividing by a common
normalizer D, the tape has negligible damage, and the spark mass
bounds apply (division matters in these bounds as well). Compare
prices in that same currency. This lets one zoom into, say, a
one-term splitting challenge—without needing to first certify
prices for the Year chamber after such a rescaling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

namespace Scaled
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {x : Qty} {y : Col → ℝ} {m : I → Marker} {D : I → ℝ}
variable {a b : Batch M.N} {f : Tape M a b} {P Q : Plate p}

/-- Like `Spark`, but with new mass bound. -/
structure Ready (s : Station I) (x : Qty) (y : Col → ℝ) (m : I → Marker)
    (D : I → ℝ) (a : Batch M.N) : Prop where
  allowed : Allowed s.U s.K s.F a.use
  terms : ∀ᶠ i in s.U.f, ∀ j,
    let t := (a i).term j
    deg (word t) = t.g ∧ s.F.supports (word t).width ∧
    0 ≤ (word t).width ∧ (s.K i).Marked (word t) (m i)
  slots : ∀ᶠ i in s.U.f, (m i).slots = s.F.slots
  widths (c ε) : 0 < ε → ∀ᶠ i in s.U.f, ∀ j,
    |(word ((a i).term j)).widthR c - y c| < ε
  positive (r) : r ∈ s.F.slots → ∃ k, (r, k) ∈ s.F ∧ 0 < y (r, k)
  white : s.F.White x
  le : ∀ᶠ i in s.U.f, ∀ j, x ≤ (word ((a i).term j)).width
  upper (c) : y c ≤ ↑(x c + s.pad)
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  spare : RoleSpare s.U a.use
  mass : ∃ R, ∀ᶠ i in s.U.f, weight M a i * s.unit m i / D i ≤ R

def Null (s : Station I) (p : Lamps M) (D : I → ℝ) (X : ∀ i, (p i).C) : Prop :=
  Tendsto (fun i => (p i).ν (X i) / D i) s.U.f (𝓝 0)

def Clean (s : Station I) (p : Lamps M) (D : I → ℝ) (f : Tape M a b) : Prop :=
  Null s p D (fun i => (f.map p i).ker.obj) ∧ Null s p D (fun i => (f.map p i).range.quot)

def Same (s : Station I) (p : Lamps M) (D : I → ℝ) {X : ∀ i, (p i).C}
  (L H : ∀ i, Sb (X i)) : Prop :=
  Null s p D (fun i => (L i).defect (H i)) ∧ Null s p D (fun i => (H i).defect (L i))

variable {E : Battery M}

theorem Ready.spark (h : Ready s x y m D a)
    (e : ∀ᶠ i in s.U.f, (M.bench i).rank (E i) = (D i)⁻¹) :
    Spark s x y m (amp E a) := by
  refine ⟨⟨h.allowed, h.terms, h.slots, h.widths, h.positive, ?_⟩,
    h.white, h.le, h.upper, h.gate, h.spare⟩
  obtain ⟨R, k⟩ := h.mass
  refine ⟨R, ?_⟩
  filter_upwards [e, k] with i t u
  have w : weight M (amp E a) i = weight M a i * (D i)⁻¹ := by
    rw [weight, weight, Finset.sum_mul, ← t]
    exact Finset.sum_congr rfl fun _ _ => Bench.rank_tensor ..
  rwa [w, mul_right_comm, ← div_eq_mul_inv]

/-- General principle, without specific claim eligibility conditions. -/
theorem zoom (hp : ∀ i, (p i).Full) {r : Receipts M a} {t : Receipts M b}
    (d : ∀ᶠ i in s.U.f, 0 < D i) (n : Clean s p D f)
    (h : ∀ E : Battery M, (∀ᶠ i in s.U.f, (M.bench i).rank (E i) = (D i)⁻¹) →
      ∀ g : Tape M (amp E a) (amp E b), g.Neutral s p →
      let L := fun i => (g.map p i).push (P.claim (p := amp E a) r i)
      let H := Q.claim (p := amp E b) t
      Subtle s p L H ∧ Subtle s p H L) :
    Same s p D (fun i => (f.map p i).push (P.claim r i)) (Q.claim t) := by
  choose E e using fun i => (M.bench i).has_rank (max 0 (D i)⁻¹) (le_max_left ..)
  have eg : ∀ᶠ i in s.U.f, levelOf E i = (D i)⁻¹ :=
    d.mono fun i z => (e i).trans (max_eq_right (inv_pos.mpr z).le)
  obtain ⟨g, G⟩ := boosted E p f
  have neutral : g.Neutral s p := by
    refine ⟨Tendsto.congr' ?_ n.1, Tendsto.congr' ?_ n.2⟩
    · filter_upwards [eg] with i z
      rw [boost_ker (hp i) G, z, div_eq_mul_inv]
    · filter_upwards [eg] with i z
      rw [boost_range (hp i) G, z, div_eq_mul_inv]
  obtain ⟨k, l⟩ := h E eg g neutral
  refine ⟨Tendsto.congr' ?_ k, Tendsto.congr' ?_ l⟩
  all_goals
    filter_upwards [eg] with i z
    rw [div_eq_mul_inv, ← z, ← defect_turn E (hp i), turn_push (hp i) G,
      turn_claim _ (hp i), turn_claim _ (hp i)]

/-- Fair scaled comparison of any two valid receipts. -/
theorem pay (hp : ∀ i, (p i).Full) (fair : Fair s x y m P)
    {r : Receipts M a} {t : Receipts M b}
    (d : ∀ᶠ i in s.U.f, 0 < D i) (n : Clean s p D f)
    (ha : Ready s x y m D a) (hb : Ready s x y m D b)
    (u : Receipts.Valid s.U r) (v : Receipts.Valid s.U t) :
    Same s p D (fun i => (f.map p i).push (P.claim r i)) (P.claim t) := by
  apply zoom hp d n
  intro E e g neutral
  obtain ⟨k, l⟩ := fair g (ha.spark e) (hb.spark e)
  exact ⟨k _ _ u v, l neutral _ _ u v⟩

end Scaled
end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

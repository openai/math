module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Still
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Loads
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
namespace Flight.Valid

open PIT Supply Cube Filter

variable {I : Type} {M : Machine I} {s : Station I} {n : ℕ} {φ : Flight M n} {u : Qty}
variable (h : φ.Valid s u)
include h

lemma widths : ∀ᶠ i in s.U.f, ∀ j, (fill φ.Y j i).width = level j • u := by
  filter_upwards [eventually_all.mpr h.setup.pay,h.setup.disj] with i g d j
  change ∀ k, (φ.Y k i).width = u at g
  let t := Finset.univ.filter fun k => j k = true
  have c : t.card = level j := by simp [level,t]
  funext a
  change ∑ v ∈ t.biUnion (fun k => φ.Y k i), v.width a = level j • u a
  rw [Finset.sum_biUnion (fun _ _ _ _ e => d e)]
  change ∑ k ∈ t, (φ.Y k i).width a = _
  simp only [g, Finset.sum_const,c]

lemma contents : ∀ᶠ i in s.U.f, ∀ j k,
    word (((φ.load j) i).term k) = fill φ.Y j i := by
  filter_upwards [h.gain] with i g j k
  change undeg ((φ.q i).gain j) = _
  rw [g,undeg_deg]

lemma reserve (j) :
    ∀ᶠ i in s.U.f, (φ.load j).use i ⊆ φ.all i := by
  filter_upwards [h.contents] with i g
  exact Batch.use_subset _ _ fun k => by rw [g]; exact φ.fill_sub j i

lemma weighed (j) :
    ∀ᶠ i in s.U.f, weight M (φ.load j) i = 1 := by
  filter_upwards [h.sound] with i hi
  simp [weight, load, Pkt.single, Hop.atV, hi.rank]
  change Fintype.card Unit = 1
  simp

lemma load_clear (j) :
    Clear s (D := Unit) ⟨φ.load j, fare I (level j • u) ()⟩ where
  approaches := Approaches.const (by
    have g : s.F.supports u := h.setup.approaches.supports
    intro c k
    change (level j • u c) = 0
    rw [g c k, smul_zero])
  allowed := h.setup.usage.toAllowed.mono (h.reserve j)
  term := by
    filter_upwards [h.contents,h.widths,h.gain] with i a b c k
    dsimp only
    rw [a]
    exact ⟨(c j).symm,b j⟩

lemma loads (j) : Sack.Load s φ.all (level j • u) (φ.load j) where
  width := ⟨_,(h.load_clear j).approaches,(h.load_clear j).term⟩
  reserve := h.reserve j
  bound := ⟨1,(h.weighed j).mono fun _ e => e.le⟩

lemma parcel (j) :
    Parcel M s (D := Unit) (openLane I) ⟨φ.load j, fare I (level j • u) ()⟩ where
  toClear := h.load_clear j
  usage := h.setup.usage.mono (h.reserve j)
  bound := (h.loads j).bound

lemma floats {x a y m c}
    (start : Swell M s x a y m c) (apart : apartFrom s a.use φ.all)
    (bef : s.Before φ.all (fun i => (m i).word)) (j) :
    Swell M s (rates x u j) (a.mul (φ.load j))
      (fun i => rates (y i) u j) m c where
  marked := by
    refine start.marked.mul (h.parcel j) ?_ ?_
    · filter_upwards [apart,h.reserve j] with i d e using d.mono_right e
    · filter_upwards [bef,h.reserve j] with i d e using d.mono e (Finset.Subset.refl _)
  white := by
    have nn (i) : 0 ≤ level j • u i := nsmul_nonneg (h.setup.nonneg i) _
    refine ⟨start.white.supports.add (h.load_clear j).approaches.supports,
      fun i => add_nonneg (start.white.nonneg i) (nn i), ?_⟩
    intro r hr
    obtain ⟨k,e⟩ := start.white.positive r hr
    exact ⟨k, add_pos_of_pos_of_nonneg e (nn _)⟩
  mass := start.mass.congr' <| by
    filter_upwards [h.weighed j] with i g
    rw [weight_mul,g,mul_one]

end Flight.Valid

open PIT Supply

variable {I : Type}

theorem floatsBox (M : Machine I) (s : Station I) : FloatsBox M s :=
  fun valid => valid.floats

theorem floatsLoads (M : Machine I) (s : Station I) : FloatsLoads M s :=
  ⟨floatsBox M s, fun valid => valid.loads⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

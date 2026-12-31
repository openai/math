module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! Calibrated positive swells. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty} {a : Batch M.N}
  {y : I → Qty} {m : I → Marker} {c : ℝ}

lemma Swell.swarm (h : Swell M s x a y m c) (pad : 0 ≤ s.pad) : Swarm s x a :=
  h.marked.swarm pad h.white

namespace Calories
variable {p : Lamps M} {vol : Qty → ℝ} (k : Calories s p vol)
include k

lemma holds (h : Swell M s x a y m c) : HasRoom s.U p a :=
  k.hasRoom (h.swarm k.pad.ge)

lemma iff_badge (h : Shoal s x a) (w : s.F.White x) (b : PIT.Badge s a m) :
    Tendsto (fun i => weight M a i * s.unit m i) s.U.f (𝓝 c) ↔
      Tendsto (fun i => len _ (glow p a i)) s.U.f (𝓝 (c * vol x)) := by
  let v : Stamping a := fun i _ => m i
  have hv : v.Valid s := b.mono fun _ z j => ⟨z.1 j, z.2.1.1, z.2.2⟩
  rw [← k.iff h w hv]
  simp only [weight, Finset.sum_mul]
  rfl

lemma swell (v : Clear s ⟨a, x, y, ()⟩)
    (r : s.Open a.use) (w : s.F.White x) (b : PIT.Badge s a m)
    (t : Tendsto (fun i => len _ (glow p a i)) s.U.f (𝓝 (c * vol x))) :
    Swell M s x a y m c := by
  have q := (k.iff_badge (v.shoal k.pad.ge r) w b).mpr t
  exact ⟨⟨v, r, b, bounded_above q⟩, w, q⟩

lemma exists_swell (v : Clear s ⟨a, x, y, ()⟩)
    (r : s.Open a.use) (w : s.F.White x) (b : PIT.Badge s a m)
    (t : HasRoom s.U p a) :
    ∃ c, Swell M s x a y m c := by
  set z := limUnder s.U.f (fun i => len _ (glow p a i))
  refine ⟨z / vol x, k.swell v r w b ?_⟩
  rw [div_mul_cancel₀ _ (k.pos w).ne']
  exact tendsto_bounded t (.of_forall fun _ => (len _).nonneg _)

lemma swarm (h : Shoal s x a) (w : s.F.White x)
    (v : ∀ᶠ i in s.U.f, ∀ j, ∃ u, (s.K i).Marked (word ((a i).term j)) u ∧
      u.slots = s.F.slots ∧ s.Gate u)
    (r : HasRoom s.U p a) : Swarm s x a := by
  obtain ⟨m, e⟩ : ∃ m : Stamping a, m.Valid s := by
    let P (i) := ∀ j, ∃ u, (s.K i).Marked (word ((a i).term j)) u ∧
      u.slots = s.F.slots ∧ s.Gate u
    choose! m hm using fun i (hi : P i) j => hi j
    exact ⟨m, mem_of_superset v fun i => hm i⟩
  exact (k.of_hasRoom h w e r).swarm

lemma rank_bound (t : HasRoom s.U p a) :
    ∃ c, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value a i) ≤ c := by
  obtain ⟨b, hb, tb⟩ := k.scale
  obtain ⟨d, hd⟩ := t
  refine ⟨d / (b/2), ?_⟩
  filter_upwards [hd, tb.eventually (le_mem_nhds (half_lt_self hb))] with i hi hi'
  rw [le_div_iff₀' (half_pos hb)]
  refine (mul_le_mul_of_nonneg_right hi' (Bench.rank_nonneg ..)).trans ?_
  rwa [← Bench.Eye.len_eval]

lemma worthy [Serre.Available.{0}] : Worthy s p vol where
  fits := k.holds
  price h :=
    tendsto_nhds_unique (len_meal (k.holds h))
      ((k.iff_badge (h.swarm k.pad.ge).toShoal h.white h.marked.badge).mp h.mass)

end Calories
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

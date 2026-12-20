/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Twin
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

section
omit [PrismAPI]

lemma slab_count (hp : z.Has p) (k : ℕˢ) (t : Slot) :
    ∃ n : ℕˢ, t.m z.n ≤ p.nat ^ k * n ∧
      z.fare p n =ₐ[z.G.v] t.t / p.num ^ k * p.log := by
  have g : 1 ≤ p.num ^ k := by
    standardize; exact one_le_pow₀ (by exact_mod_cast p.property.one_lt.le)
  refine ⟨z.step p (z.ask p t / p.num^k), ?_,?_⟩
  · generalize h : z.step _ _ = n
    rw [← show ((t.m z.n : ℤˢ) ≤ ((p.nat ^ k * n : ℕˢ) : ℤˢ)) ↔
        t.m z.n ≤ p.nat^k * n from by
      standardize; exact_mod_cast Iff.rfl,← z.fare_mono p]
    calc
      _ ≤ p.num^k * z.fare p n := (div_le_iff₀' (by trop)).mp
        (by rw [← h]; exact (z.fare_step ..).1)
      _ = _ := by standardize; push_cast; ring
  · rw [div_mul_eq_mul_div]
    refine (z.step_approx hp (by trop)).trans ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (z.ask_approx hp t).mul_right (by trop)

lemma fare_add_nat (p) (a b : ℕˢ) :
    z.fare p (a + b : ℕˢ) = z.fare p a + z.fare p b := by
  rw [← z.fare_add]; standardize; simp

lemma sub_le_fare_nat (p) (a b : ℕˢ) :
    z.fare p a - z.fare p b ≤ z.fare p (a - b : ℕˢ) := by
  rw [sub_le_iff_le_add,← z.fare_add_nat,z.fare_mono]
  standardize; omega

end
variable {z} {s t : Slot} {k : ℕˢ}

namespace Pairing
variable (h : z.Pairing s t p k)
include h

lemma slit_high_above :
    ∃ g : ℕˢ, z.fare p g =ₐ[z.G.v] (s.t + t.t / p.num^k) * p.log ∧
      z.ballast g ◃ z.plain (p := p) t ≤ z.slit t s := by
  obtain ⟨n,a,b⟩ := z.slab_count h.has k t
  refine ⟨s.m z.n + n,?_,?_⟩
  · rw [add_mul,z.fare_add_nat]; exact (z.ask_approx h.has s).add b
  refine z.through_lit (z.ghost_slit ..) (fun c y => ?_)
  have f := h.fit
  astd with f y a; simp only [lane_reduce,zpow_natCast,← (f.on y).2.1]
  exact Cabin.slit_upper (f.lt y) (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2])

lemma slit_high_below :
    ∃ g : ℕˢ, (s.t - t.t / p.num^k) * p.log ≤ₐ[z.G.v] z.fare p g ∧
      z.slit t s ≤ z.ballast g ◃ z.plain (p := p) t := by
  obtain ⟨n,a,b⟩ := z.slab_count h.has k t
  refine ⟨s.m z.n - n,?_,?_⟩
  · have l : z.ask p s - z.fare p n ≤ z.fare p (s.m z.n - n : ℕˢ) :=
      z.sub_le_fare_nat ..
    rw [sub_mul]; trop [z.ask_approx h.has s]
  refine z.through_lit (z.ghost_wind_berth ..) (fun c y => ?_)
  have f := h.fit
  astd with f y a; simp only [lane_reduce,zpow_natCast,← (f.on y).2.1]
  exact Cabin.slit_lower (f.lt y) (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2])
end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square

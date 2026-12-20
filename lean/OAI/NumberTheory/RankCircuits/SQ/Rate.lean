/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Coat
public import OAI.NumberTheory.RankCircuits.Square.STA.Width
public import OAI.NumberTheory.RankCircuits.Tally.X

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Fixture

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} (a : Fixture z)

/-- Sites of possible extra cost. -/
def pool : HFinset hPrimes :=
  HFinset.filter ★[k := z.k, q := z.q, x := a.p₀, y := a.p₁, w := a.p₂]
    ((fun p : Nat.Primes => p ≠ q ∧ (p=x ∨ p=y ∨ p=w ∨
      ((p.val : ℤ) ∣ NumberField.discr k.K)))) z.primes

theorem mem_pool {p} : p ∈ a.pool ↔
    z.Has p ∧ p ≠ z.q ∧ (p=a.p₀ ∨ p=a.p₁ ∨ p=a.p₂ ∨ z.k.Ram p) := by
  unfold pool; standardize; simp only [Finset.mem_filter]

theorem off_pool {p} (hp : z.Has p) (h : p ∉ a.pool) : a.base p = .canon := by
  by_cases e : p = z.q
  · subst p; exact a.base_q
  rw [mem_pool] at h
  push Not at h
  obtain ⟨x,y,w,r⟩ := h hp e
  simp [a.base_at,x,y,w,r]

theorem exists_cap : ∃ b : ℝˢ, 1 ≤ b ∧ b ≼ 1 ∧
    ∀ p ∈ a.pool, HPrime.num p + z.k.diff p ≤ b := by
  have ne : a.p₀ ∈ a.pool := a.mem_pool.mpr ⟨a.has₀,a.ne₀,.inl rfl⟩
  obtain ⟨q,hq,h⟩ : ∃ q ∈ a.pool, ∀ p ∈ a.pool,
      HPrime.num p + z.k.diff p ≤ HPrime.num q + z.k.diff q := by
    standardize with ne
    exact Finset.exists_max_image _ (fun p => _) ⟨_,ne⟩
  obtain ⟨_,n,s⟩ := a.mem_pool.mp hq
  have d := a.diff q n
  have m : HPrime.num q ≼ 1 := by
    rcases s with rfl|rfl|rfl|r
    · exact a.num₀
    · exact a.num₁
    · exact a.num₂
    · exact a.ram q r
  exact ⟨HPrime.num q + z.k.diff q, by trop, by trop, h⟩

def cap := a.exists_cap.choose

@[trop_trigger cap] theorem cap_bounds : 1 ≤ a.cap ∧ a.cap ≼ 1 :=
  ⟨a.exists_cap.choose_spec.1,a.exists_cap.choose_spec.2.1⟩

theorem cap_at {p} (hp : p ∈ a.pool) : HPrime.num p + z.k.diff p ≤ a.cap :=
  a.exists_cap.choose_spec.2.2 p hp

theorem pool_card :
    0 ≤ (HFinset.card a.pool : ℝˢ) ∧ (HFinset.card a.pool : ℝˢ) ≤ a.cap+1 := by
  refine ⟨by standardize; positivity, Setup.prime_count_bound _ (by trop) ?_⟩
  intro p hp
  trop [a.cap_at hp]

instance : z.G.Light a.pool := ⟨by rtrop [a.pool_card]⟩

private theorem res_pair_bound {G : Scale} {x y z : ℝˢ}
    (h : x+y ≤ z) (m : G.Mod x ∧ G.Mod y ∧ G.Mod z) :
    G.res x + G.res y ≤ G.res z := by rtrop

def perSite := 10*a.cap

def extra : ℝˢ := (HFinset.card a.pool : ℝˢ) * a.perSite

@[trop_trigger perSite] theorem site_bounds :
    1 ≤ a.perSite ∧ a.perSite ≼ 1 := by unfold perSite; trop

@[trop_trigger extra] theorem extra_bounds :
    0 ≤ a.extra ∧ a.extra ≼ 1 := by unfold extra; trop [a.pool_card]

/-- Limited constant in degree bounds for the base swatch. -/
def K : ℝˢ := (z.K0 + 2) + a.extra

@[trop_trigger K] theorem K_bounds : 1 ≤ a.K ∧ a.K ≼ 1 := by
  unfold K; trop [z.bound_K0]

@[internal] def tax (s : Slot) : ℝˢ := a.K * s.self

@[trop_trigger tax] theorem tax_eq (s : Slot) : a.tax s = a.K * s.self := rfl

theorem tax_add (s : Slot) : a.tax s = z.tax s + a.extra * s.self :=
  add_mul _ _ _

variable {s : Slot}

theorem under_ratio (s : Slot) : z.Under s a.base .ratio := by
  intro p hp
  rw [a.base_at]
  split
  · exact z.under_refl s .ratio p hp
  split
  · exact z.under_ratio s p hp
  · exact ((z.under_sep s).trans (z.under_ratio s)) p hp

theorem cost_bound (hs : z.Live s) {p : HPrime} (h : p ∈ a.pool) :
    z.cost s p (a.base p) ≤ z.G.res (10*a.cap * s.self) := by
  have hp := (a.mem_pool.mp h).1
  refine (z.cost_mono hs hp (a.worn_base _ hp) z.valid_ratio (a.under_ratio s p hp)).trans ?_
  refine (z.cost_ratio_le hs hp).trans ?_
  refine (add_le_add (z.cost_sep_le hs hp) le_rfl).trans ?_
  have r : s.t * s.nu * z.coal p + s.t * p.log * s.nu ≤ 10*a.cap * s.self := by
    cash only [z.coal_bounds p, a.cap_at h, a.cap_bounds.1, s.t_pos, s.nu_pos, s.self_bounds.1,
      p.log_bounds.2, z.k.diff_nonneg p, s.t*s.nu]
  exact res_pair_bound r (by trop only [hs,hp])

theorem index_nonneg (hs : z.Live s) : 0 ≤ z.index s a.base := by
  unfold Station.index
  apply Scale.sumOn_nonneg
  · legal
  intro p hp
  rw [← z.cost_canon hs hp]
  exact z.cost_mono hs hp z.valid_canon (a.worn_base p hp) (a.under_base s p hp)

theorem index_le (hs : z.Live s) :
    z.index s a.base ≤ z.G.res (a.extra * s.self) := by
  have sub : a.pool ⊆ z.primes := fun _ h => (a.mem_pool.mp h).1
  calc
    _ = Scale.sumOn a.pool (fun p => z.cost s p (a.base p)) := by
      symm
      apply Scale.sumOn_subset _ sub
      · intro p hp h
        rw [a.off_pool hp h]
        exact z.cost_canon hs hp
      · legal
    _ ≤ Scale.sumOn a.pool (fun _ => z.G.res (a.perSite * s.self)) := by
      apply Scale.sumOn_mono
      · legal
      · legal
      intro p hp
      exact a.cost_bound hs hp
    _ = _ := by
      rw [Scale.sumOn_const a.pool,extra,mul_assoc]
      symm
      exact Scale.res_mul (by trop only [a.pool_card]) (by trop only [hs])

theorem index_bound (hs : z.Live s) :
    z.index s a.base ≤ₐ[z.u.v] a.extra * s.self := by
  rtrop only [a.index_le hs, hs]

variable {x : ℝˢ}

theorem bill_canon (hs : z.Live s) (hx : z.u.Mod x) :
    (z.slot s x a.base).Budget z.u (z.slot s x .canon) (Hom.id _) (a.extra * s.self) := by
  have f := (z.slot_shrink hs x z.worn_canon a.worn_base (a.under_base s)).bill
  apply f.reverse.relax
  trop only [a.index_bound hs, z.slot_vol hs hx a.worn_base, z.slot_vol_canon hs hx]

theorem base_upper (hs : s.Mod z.u) (hx : z.u.Mod x) (U) :
    (z.slot s x a.base).d U ≤ₐ[z.u.v] a.tax s + max x 0 * s.nu := by
  rw [a.tax_add]
  have hl : z.Live s := by trop
  trop only [(a.bill_canon hl hx).change U, z.slot_upper_canon hs hx U]

theorem base_vol_lower (hs : z.Live s) (hx : z.u.Mod x) :
    -(s.mu * s.nu) + x * s.nu ≤ₐ[z.u.v] (z.slot s x a.base).vol := by
  rtrop only [a.index_nonneg hs, z.slot_vol hs hx a.worn_base, z.intercept_lower hs]

theorem base_vol_upper (hs : s.Mod z.u) (hx : z.u.Mod x) :
    (z.slot s x a.base).vol ≤ₐ[z.u.v] a.tax s + x * s.nu := by
  have hl : z.Live s := by trop
  have h0 : z.u.Mod 0 := by trop
  have b := a.base_upper hs h0 ⊤
  rw [Bundle.d_top] at b
  trop only [b, z.slot_vol hl hx a.worn_base, z.slot_vol hl h0 a.worn_base]

end OAI.NumberTheory.RankCircuits.SQ.Fixture

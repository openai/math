module

public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Finite products over places

For global height estimates.
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {F : Type} [Field F] [NumberField F]

/-- Nonnegative place factors, one almost everywhere, weighted by absolute degrees. -/
structure PlaceProd (f : Place F → ℝ) (a : ℝ) : Prop where
  nonneg (v) : 0 ≤ f v
  tail : ∀ᶠ v in cofinite, f v = 1
  eq : a = ∏ᶠ v, f v ^ absDegree v.Comp

namespace PlaceProd

variable {f g : Place F → ℝ} {a b : ℝ}

lemma congr (h : PlaceProd f a) (e : ∀ v, f v = g v) : PlaceProd g a :=
  funext e ▸ h

lemma one : PlaceProd (fun _ : Place F => 1) 1 :=
  ⟨fun _ => zero_le_one, Eventually.of_forall fun _ => rfl, by simp⟩

lemma eq_prod (h : PlaceProd f a) {s : Finset (Place F)}
    (hs : ∀ v ∉ s, f v = 1) :
    a = ∏ v ∈ s, f v ^ absDegree v.Comp := by
  rw [h.eq, finprod_eq_prod_of_mulSupport_subset]
  exact fun v hv => by_contra fun hn => hv (by simp [hs v hn])

lemma eventually_eq_prod (h : PlaceProd f a) :
    ∀ᶠ s : Finset (Place F) in atTop, a = ∏ v ∈ s, f v ^ absDegree v.Comp := by
  have ht : Set.Finite {v | f v ≠ 1} := h.tail
  filter_upwards [eventually_ge_atTop ht.toFinset] with s hs
  exact h.eq_prod fun v hv => by_contra fun hn => hv (hs (ht.mem_toFinset.mpr hn))

lemma of_eventually (h : ∀ v, 0 ≤ f v) (ht : ∀ᶠ v in cofinite, f v = 1)
    (ha : ∀ᶠ s : Finset (Place F) in atTop, a = ∏ v ∈ s, f v ^ absDegree v.Comp) :
    PlaceProd f a := by
  refine ⟨h, ht, ?_⟩
  obtain ⟨_, h₁, h₂⟩ := (ha.and (eventually_eq_prod ⟨h, ht, rfl⟩)).exists
  exact h₁.trans h₂.symm

lemma mul (h : PlaceProd f a) (k : PlaceProd g b) :
    PlaceProd (fun v => f v * g v) (a * b) := by
  refine of_eventually (fun v => mul_nonneg (h.nonneg v) (k.nonneg v)) ?_ ?_
  · filter_upwards [h.tail, k.tail] with v hf hg; rw [hf, hg, mul_one]
  · filter_upwards [h.eventually_eq_prod, k.eventually_eq_prod] with s hf hg
    simp [hf, hg, mul_pow, Finset.prod_mul_distrib]

lemma pow (h : PlaceProd f a) (n : ℕ) : PlaceProd (fun v => f v ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using (one (F := F))
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma prod {ι : Type*} {f : ι → Place F → ℝ} {a : ι → ℝ}
    (s : Finset ι) (h : ∀ i, PlaceProd (f i) (a i)) :
    PlaceProd (fun v => ∏ i ∈ s, f i v) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (F := F))
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

lemma le (h : PlaceProd f a) (k : PlaceProd g b) (he : ∀ v, f v ≤ g v) :
    a ≤ b := by
  obtain ⟨s, ha, hb⟩ := (h.eventually_eq_prod.and k.eventually_eq_prod).exists
  rw [ha, hb]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (h.nonneg _) _)
    fun v _ => pow_le_pow_left₀ (h.nonneg v) (he v) _

lemma unique (h : PlaceProd f a) (k : PlaceProd g b) (he : ∀ v, f v = g v) :
    a = b := (h.congr he).eq.trans k.eq.symm

lemma pos (h : PlaceProd f a) (hf : ∀ v, 0 < f v) : 0 < a := by
  obtain ⟨_, ha⟩ := h.eventually_eq_prod.exists
  rw [ha]
  exact Finset.prod_pos fun _ _ => pow_pos (hf _) _

lemma one_le (h : PlaceProd f a) (hf : ∀ v, 1 ≤ f v) : 1 ≤ a := one.le h hf

lemma le_all (h : PlaceProd f a) (hf : ∀ v, 1 ≤ f v) (v : Place F) :
    f v ^ absDegree v.Comp ≤ a := by
  classical
  obtain ⟨s, ha, hs⟩ := (h.eventually_eq_prod.and (eventually_ge_atTop {v})).exists
  rw [ha, ← Finset.mul_prod_erase _ _ (hs (Finset.mem_singleton_self v))]
  exact le_mul_of_one_le_right (pow_nonneg (h.nonneg _) _)
    (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (hf _))

lemma continuous {X : Type*} [TopologicalSpace X] {f : X → Place F → ℝ} {a : X → ℝ}
    (h : ∀ x, PlaceProd (f x) (a x)) (hc : ∀ v, Continuous (fun x => f x v))
    (ht : ∀ x, ∀ᶠ z : X × Place F in 𝓝 x ×ˢ cofinite, f z.1 z.2 = 1) :
    Continuous a := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨U, hu, V, hv, hs⟩ := mem_prod_iff.mp (ht x)
  have hfin : Set.Finite Vᶜ := hv
  have hp : Continuous (fun y => ∏ v ∈ hfin.toFinset, f y v ^ absDegree v.Comp) := by
    fun_prop
  refine hp.continuousAt.congr ?_
  filter_upwards [hu] with y hy
  exact ((h y).eq_prod fun v hn =>
    hs (show (y, v) ∈ U ×ˢ V from ⟨hy, by simpa using hn⟩)).symm

end PlaceProd
end OAI.NumberTheory.Langlands

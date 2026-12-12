module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.UniformCost

/-!
# Growth control under binary operations

Here we work with global complexity (compare PeriodBounds.OperatorBounds.ResourceBounds, PeriodBounds.TensorArrays.PresentationComplexity).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {X Y : Type}

namespace Clay

variable {J : Type} [Fintype J]

lemma zero_sites (c : Clay) : 0 ∈ c.sites :=
  Finset.mem_insert_self ..

lemma mem_sites (c : Clay) (x) :
    x ∈ c.sites ↔ x = 0 ∨ ∃ i : c.I, x ∈ (c.g i).portLayout.sites := by
  rw [sites, Stamp.sites, Finset.mem_insert, PortLayout.mem_tagSites]

lemma mem_sites_sigma (c : J → Clay) (x) :
    x ∈ (sigma c).sites ↔ x = 0 ∨ ∃ j, x ∈ (c j).sites := by
  by_cases h : x = 0
  · exact iff_of_true (by rw [h]; exact zero_sites _) (.inl h)
  simp only [mem_sites,h,false_or]
  exact Sigma.exists

lemma sites_prod (c d : Clay) : (c.prod d).sites ⊆ c.sites ∪ d.sites := by
  rw [← stack_sites c, ← stack_sites d, ← PortLayout.sites_prod]
  exact (c.pair d c.std d.std).sites_le

lemma Positive.sigma {c : J → Clay} (h : ∀ j, (c j).Positive) : (sigma c).Positive :=
  fun z => h z.1 z.2

lemma Positive.prod {c d : Clay} (a : c.Positive) (b : d.Positive) :
    (c.prod d).Positive :=
  fun z => ⟨⟨(a z.1).some,(b z.2).some⟩⟩

end Clay

lemma Tablet.sites_sum (p : Tablet X) (q : Tablet Y) :
    (p.sum q).clay.sites = p.clay.sites ∪ q.clay.sites := by
  ext x
  change x ∈ (Clay.sigma (bricks (p.sides q))).sites ↔ _
  rw [Clay.mem_sites_sigma, Finset.mem_union, Bool.exists_bool]
  exact or_iff_right_of_imp (fun h => .inl (h.symm ▸ Clay.zero_sites _))

namespace Bound

variable {r d e L M : ℝ} {k l : ℕ} {a b : Clay}

lemma nonneg (h : Bound r d L k a) : 0 ≤ L :=
  zero_le_one.trans h.one_le

private lemma combine (h : Bound r d L k a) (g : Bound r e M l b)
    (hr : 0 < r) {c : Clay} (s : c.sites ⊆ a.sites ∪ b.sites)
    {T : ℝ} (t : L + M ≤ T) :
    c.std.portLayout.rad ≤ T * r ∧ (c.sites.card : ℝ) ≤ T := by
  refine ⟨?_, le_trans ?_ t⟩
  · apply le_trans (b := max a.std.portLayout.rad b.std.portLayout.rad)
    · apply le_trans _ (PortLayout.rad_prod_le ..)
      apply Finset.sup'_mono
      rw [PortLayout.sites_prod]
      simpa only [Clay.std,Stamp.std_sites] using s
    · exact max_le (h.rad.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right g.nonneg).trans t) hr.le))
        (g.rad.trans (mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_left h.nonneg).trans t) hr.le))
  · apply le_trans _ (add_le_add h.sites g.sites)
    exact_mod_cast (Finset.card_le_card s).trans (Finset.card_union_le ..)

lemma sum (p : Tablet X) (q : Tablet Y)
    (h : Bound r d L k p.clay) (g : Bound r d M l q.clay)
    (hr : 0 < r) (hd : 0 < d) :
    Bound r d (L+M) (max k l) (p.sum q).clay := by
  obtain ⟨r',s'⟩ := h.combine g hr (p.sites_sum q).subset le_rfl
  refine ⟨r',s',?_,?_⟩
  · rw [Tray.sum_size,add_mul]
    exact add_le_add h.size g.size
  · rw [Tray.sum_number,Nat.cast_add,add_mul]
    exact add_le_add (h.mono hr hd le_rfl (le_max_left ..)).number
      (g.mono hr hd le_rfl (le_max_right ..)).number

lemma prod (h : Bound r d L k a) (g : Bound r e M l b)
    (hr : 0 < r) (hd : 0 < d) (he : 0 < e) :
    Bound r (d*e) (max (L+M) (L*M)) (k+l) (a.prod b) := by
  obtain ⟨r',s'⟩ := h.combine g hr (a.sites_prod b) (le_max_left _ (L*M))
  refine ⟨r',s',?_,?_⟩
  · rw [Clay.prod_size]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    rw [mul_mul_mul_comm L]
    exact mul_le_mul h.size g.size b.size_nonneg (a.size_nonneg.trans h.size)
  · rw [Clay.prod_number, Nat.cast_mul, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    rw [mul_mul_mul_comm L]
    exact mul_le_mul h.number g.number (by positivity) (mul_nonneg h.nonneg (by positivity))

end Bound

lemma Tablet.positive_sum (p : Tablet X) (q : Tablet Y)
    (h : p.clay.Positive) (g : q.clay.Positive) :
    (p.sum q).clay.Positive := by
  apply Clay.Positive.sigma
  rintro (_|_); exact h; exact g

lemma Tablet.thin_sum (p : Tablet X) (q : Tablet Y)
    (h : p.clay.Thin) (g : q.clay.Thin) :
    (p.sum q).clay.Thin := by
  apply Clay.Thin.sigma
  rintro (_|_); exact h; exact g

variable {ι : Type} {m : ValuedScale ι} {d e : Bulk ι}

lemma Funded.sum {X Y : Frame ι}
    {p : ∀ i, Tablet (X i)} {q : ∀ i, Tablet (Y i)}
    (h : Funded m d X p) (g : Funded m d Y q) :
    Funded m d (X.sum Y) (fun i => (p i).sum (q i)) :=
  let ⟨_,_,a⟩ := h
  let ⟨_,_,b⟩ := g
  ⟨_,_,fun i => Bound.sum _ _ (a i) (b i) (m.step_pos i) (d.pos i)⟩

lemma Budget.prod {c c' : ι → Clay} (h : Budget m d c) (g : Budget m e c') :
    Budget m (d*e) (fun i => (c i).prod (c' i)) :=
  let ⟨_,_,a⟩ := h
  let ⟨_,_,b⟩ := g
  ⟨_,_,fun i => (a i).prod (b i) (m.step_pos i) (d.pos i) (e.pos i)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

module

public import OAI.NumberTheory.RankCircuits.Flow.Raw
public import OAI.NumberTheory.RankCircuits.Flow.TestLemmas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow


private theorem ray {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y d : ℝ} (c : ℝ)
    (h : ∀ t, 1 ≤ t → f (x + t * (y - x)) ≤ c + t * d) :
    f y ≤ f x + d := by
  by_contra! k
  obtain ⟨t, ht⟩ := exists_gt (max 1 ((c - f x) / (f y - (f x + d))))
  obtain ⟨ht, hk⟩ := max_lt_iff.mp ht
  rw [div_lt_iff₀ (sub_pos.mpr k)] at hk
  have tp : 0 < t := zero_lt_one.trans ht
  have a : 0 ≤ (t - 1) / t := div_nonneg (sub_nonneg.mpr ht.le) tp.le
  have b : 0 ≤ 1 / t := by positivity
  have e := hf.2 (Set.mem_univ x) (Set.mem_univ (x + t * (y - x))) a b (by field_simp; ring)
  simp only [smul_eq_mul] at e
  rw [show (t - 1) / t * x + 1 / t * (x + t * (y - x)) = y by field_simp; ring] at e
  field_simp at e
  linarith [h t ht.le]

private theorem ray_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ)
    (h : ∀ z, f z ≤ c) (x y) : f x = f y := by
  have step (a b) : f b ≤ f a + 0 := ray hf c (fun _ _ ↦ by simpa using h _)
  exact le_antisymm (by simpa using step y x) (by simpa using step x y)

private theorem ray_flat {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ} (d : ℝ)
    (h : ∀ t, d ≤ t → f t = c) : c ≤ f 0 := by
  let y := max d 0
  have : f y ≤ f 0 + 0 := by
    refine ray hf c (fun t ht ↦ ?_)
    rw [zero_add, sub_zero, h, mul_zero, add_zero]
    exact (le_max_left d 0).trans (le_mul_of_one_le_left (le_max_right ..) ht)
  rwa [add_zero, h y (le_max_left ..)] at this

namespace Ctx

variable {F : Flow} {P : Ports} {A B : Type} {d : ℝ}
variable (c c' : Ctx F)

theorem exact_sym_le (s) (i) :
    Test.exact (s i) (c.sym i) ≤ (c.reveals s : Test P _) :=
  Test.le_total (fun j ↦ Test.exact (s j) (c.sym j)) i

/-- All identity information is available when all symbols have been revealed. -/
theorem exact_id_le_of_sym {t : Test P c.Ω}
    (h : ∀ i, Test.exact d (c.sym i) ≤ t) :
    Test.exact d id ≤ t :=
  Test.exact_le.mpr fun _ _ a ↦ c.symbols.injective (funext fun i ↦ a.eq (h i))

theorem exact_id_le_reveals {s} (h : ∀ i, d ≤ s i) :
    Test.exact d id ≤ (c.reveals s : Test P _) :=
  c.exact_id_le_of_sym fun i ↦ (Test.exact_mono (h i)).trans (c.exact_sym_le s i)

theorem le_reveals {s} (h : ∀ i, d ≤ s i) {t : Test P c.Ω} (b : t.Bounded d) :
    t ≤ c.reveals s := by
  simpa using b.pull_le (Test.exact_le.mp (c.exact_id_le_reveals h))

theorem reveals_mono {s s' : c.I → ℝ} (h : s ≤ s') :
    c.reveals s ≤ (c.reveals s' : Test P _) :=
  Test.sum_le.mpr fun i _ ↦ (Test.exact_mono (h i)).trans (c.exact_sym_le _ i)

theorem reveals_bounded {s} (h : ∀ i, s i ≤ d) :
    (c.reveals s : Test P _).Bounded d :=
  Test.bounded_sum.mpr fun i _ ↦ Test.bounded_exact.mpr (h i)

@[simp] theorem reveals_prod (s s') :
    ((c.prod c').reveals (Sum.elim s s') : Test P _) =
      (c.reveals s).pull Prod.fst + (c'.reveals s').pull Prod.snd := by
  rw [reveals, Fintype.sum_sum_type]
  rw [reveals, reveals, Test.sum_pull, Test.sum_pull]
  rfl

@[simp] theorem reveals_shift (s) (d) :
    ((c.reveals s).shift d : Test P _) = c.reveals (fun i ↦ s i + d) := by
  simp [reveals]

variable [Laws F] (v : Option F.V) (s : c.I → ℝ)

@[simp] theorem Q_zero : c.Q v s 0 = 0 := Laws.empty ..

theorem Q_mono {t u} (h : t ≤ u) : c.Q v s t ≤ c.Q v s u :=
  Laws.mono c v s (h.trans Test.fst_le)

theorem Q_nonneg (t) : 0 ≤ c.Q v s t :=
  (c.Q_zero v s).ge.trans (c.Q_mono v s Test.nonneg)

theorem Q_eq_zero {t} (h : t ≤ c.reveals s) : c.Q v s t = 0 :=
  le_antisymm ((Laws.mono c v s (h.trans Test.snd_le)).trans (c.Q_zero v s).le)
    (c.Q_nonneg ..)

theorem Q_add_eq {t u} (h : u ≤ t + c.reveals s) :
    c.Q v s (t + u) = c.Q v s t :=
  le_antisymm (Laws.mono c v s (Test.add_le.mpr ⟨Test.fst_le, h⟩))
    (c.Q_mono v s Test.fst_le)

theorem Q_reveals {s' : c.I → ℝ} (h : s ≤ s') :
    c.Q v s (c.reveals s') = ∑ i, (s' i - s i) * F.e (c.desk i) := by
  simpa using Laws.ready c v h 0

theorem Q_exact_inj (h : ∀ i, s i ≤ d) {f : c.Ω → A} (inj : Function.Injective f) :
    c.Q v s (.exact d f) = ∑ i, (d - s i) * F.e (c.desk i) := by
  rw [← c.Q_reveals v s (s' := fun _ ↦ d) h]
  refine le_antisymm (c.Q_mono v s ?_) (c.Q_mono v s ?_)
  · exact c.le_reveals (d := d) (fun _ ↦ le_rfl) (by simp)
  · exact Test.sum_le.mpr fun i _ ↦ Test.exact_le.mpr fun _ _ a ↦
      congrArg (c.sym i) (inj (a.eq le_rfl))

theorem Q_bound (h : ∀ i, s i ≤ d) {t} (b : t.Bounded d) :
    c.Q v s t ≤ ∑ i, (d - s i) * F.e (c.desk i) := by
  rw [← c.Q_reveals v s (s' := fun _ ↦ d) h]
  exact c.Q_mono v s (c.le_reveals (fun _ ↦ le_rfl) b)

/-- Invariance under common translation. -/
@[simp] theorem Q_shift (t) (x) :
    c.Q v (fun i ↦ s i + x) (t.shift x) = c.Q v s t := by
  obtain ⟨d, hd⟩ := (Set.finite_range s).bddAbove
  obtain ⟨e, he⟩ := t.exists_bounded
  let f x := c.Q v (fun i ↦ s i + x) (t.shift x)
  have cv : ConvexOn ℝ Set.univ f := by
    simpa [f] using Laws.convex c v (fun x i ↦ s i + x) (by simp) 0 t
  have bd (z) : f z ≤ ∑ i, (max d e - s i) * F.e (c.desk i) := by
    have hb i : s i + z ≤ max d e + z :=
      add_le_add_left ((hd (Set.mem_range_self i)).trans (le_max_left ..)) _
    simpa using c.Q_bound v (fun i ↦ s i + z) hb ((he.mono (le_max_right d e)).shift z)
  simpa [f] using ray_const cv _ bd x 0

theorem Q_aligned (d) {x} (hx : 0 ≤ x) (f : c.Ω → A) :
    c.Q v (fun _ ↦ d) (.exact (d + x) f) ≤ x * c.ent f := by
  have h := Laws.aligned c v x hx f
  rw [← c.Q_shift _ _ _ d] at h
  simpa [add_comm] using h

/-! Growth -/

/-- Charging a subtest moved deeper at most the entropy of a signal that entails it. -/
theorem Q_growth {f : c.Ω → A} (t : Test (F.ports v) c.Ω)
    {u} (h : u ≤ Test.exact d f) {x : ℝ} (hx : 0 ≤ x) :
    c.Q v s (t + u.shift x) ≤ c.Q v s (t + u) + x * c.ent f := by
  obtain ⟨d₁, h₁⟩ := (Set.finite_range s).bddAbove
  obtain ⟨d₂, h₂⟩ := t.exists_bounded
  let e := max (max d d₁) d₂
  let s' : c.I → ℝ := fun _ ↦ e
  have hs : s ≤ s' := fun i ↦
    (h₁ (Set.mem_range_self i)).trans ((le_max_right ..).trans (le_max_left ..))
  have ht : t ≤ c.reveals s' :=
    c.le_reveals (fun _ ↦ le_max_right ..) h₂
  have hu := h.trans (Test.exact_mono (show d ≤ e from le_max_of_le_left (le_max_left ..)))
  let g z := c.Q v s (t + u.shift z)
  have cv : ConvexOn ℝ Set.univ g :=
    Laws.convex c v (fun _ ↦ s) (fun _ ↦ .inr (fun _ ↦ rfl)) t u
  suffices g x ≤ g 0 + x * c.ent f by simpa [g] using this
  refine ray cv (∑ i, (s' i - s i) * F.e (c.desk i)) (fun a ha ↦ ?_)
  rw [sub_zero, zero_add, add_comm, ← mul_assoc]

  refine le_trans ?_ (add_le_add_left (c.Q_aligned v e (mul_nonneg (by linarith) hx) f) _)
  rw [← Laws.ready c v hs]
  exact c.Q_mono v s (Test.add_le.mpr
    ⟨ht.trans Test.snd_le, (Test.shift_mono hu _).trans Test.fst_le⟩)

/-- Adding a request, given that a shallower version would be free. -/
theorem Q_add_le {f : c.Ω → A} (t : Test (F.ports v) c.Ω)
    {u} (h : u ≤ Test.exact d f) {x : ℝ} (hx : 0 ≤ x)
    (free : u.shift (-x) ≤ t + c.reveals s) :
    c.Q v s (t + u) ≤ c.Q v s t + x * c.ent f := by
  have l := Test.shift_mono h (-x)
  rw [Test.exact_shift] at l
  simpa [c.Q_add_eq v s free] using c.Q_growth v s t l hx

@[simp] theorem Q_prod_fst (s') (t : Test (F.ports v) c.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst) = c.Q v s t := by
  simpa using Laws.prod c c' v s s' t 0

@[simp] theorem Q_prod_snd (s') (u : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (u.pull Prod.snd) = c'.Q v s' u := by
  simpa using Laws.prod c c' v s s' 0 u

section
variable [AddCommGroup A] {t : Test (F.ports v) A}

theorem Q_pull_free (h : t.Additive) (f : c.Ω → A) (u) {g : c.Ω → A}
    (free : t.pull g ≤ c.reveals s) :
    c.Q v s (t.pull (f + g) + u) = c.Q v s (t.pull f + u) := by
  apply le_antisymm
  · exact Laws.mono c v s (Test.add_le.mpr
      ⟨h.plus (Test.fst_le.trans Test.fst_le) (free.trans Test.snd_le),
       Test.snd_le.trans Test.fst_le⟩)
  · refine Laws.mono c v s (Test.add_le.mpr ⟨?_, Test.snd_le.trans Test.fst_le⟩)
    conv => lhs; rw [← add_sub_cancel_right f g]
    exact h.sub (Test.fst_le.trans Test.fst_le) (free.trans Test.snd_le)

theorem Q_free_snd (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A)
    (b : t.Bounded d) (hs : ∀ i, d ≤ s' i) (u : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s')
      (t.pull (fun p ↦ f p.1 + g p.2) + u.pull Prod.snd) =
    c.Q v s (t.pull f) + c'.Q v s' u := by
  have l : t.pull g ≤ c'.reveals s' :=
    c'.le_reveals hs (Test.bounded_pull.mpr b)
  have l' : t.pull (g ∘ Prod.snd) ≤ (c.prod c').reveals (Sum.elim s s') := by
    rw [reveals_prod, ← Test.pull_pull]
    exact (Test.pull_mono l Prod.snd).trans Test.snd_le
  refine ((c.prod c').Q_pull_free v _ h (f ∘ Prod.fst) _ l').trans ?_
  rw [← Test.pull_pull, Laws.prod]

/-- Triangular lower bound on flow cost with independent lists of desks. -/
theorem Q_triangular (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A)
    (u : Test (F.ports v) c'.Ω) :
    c.Q v s (t.pull f) + c'.Q v s' u ≤
    (c.prod c').Q v (Sum.elim s s')
      (t.pull (fun p ↦ f p.1 + g p.2) + u.pull Prod.snd) := by
  let move x := Sum.elim s (fun i ↦ s' i + x)

  have cv := Laws.convex (c.prod c') v move (by rintro (_|_) <;> simp [move])
    (t.pull (fun p ↦ f p.1 + g p.2)) (u.pull Prod.snd)
  obtain ⟨d, b⟩ := t.exists_bounded
  obtain ⟨a, ha⟩ := (Set.finite_range s').bddBelow
  rw [show Sum.elim s s' = move 0 by simp [move], ← Test.shift_zero (u.pull Prod.snd)]
  refine ray_flat cv (d - a) (fun x hx ↦ ?_)
  rw [Test.pull_shift, c.Q_free_snd c' v s _ h f g b, c'.Q_shift]
  intro i
  have l : a ≤ s' i := ha (Set.mem_range_self i)
  linarith

theorem Q_delete (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A) :
    c.Q v s (t.pull f) ≤
    (c.prod c').Q v (Sum.elim s s') (t.pull (fun p ↦ f p.1 + g p.2)) := by
  simpa using c.Q_triangular c' v s s' h f g 0

end

/-! Entropy -/

theorem ent_nonneg (f : c.Ω → A) : 0 ≤ c.ent f := c.Q_nonneg ..

theorem ent_mono {f : c.Ω → A} {g : c.Ω → B}
    (h : ∀ ⦃x y⦄, g x = g y → f x = f y) :
    c.ent f ≤ c.ent g :=
  c.Q_mono _ _ (Test.exact_le.mpr (fun _ _ a ↦ h (a.eq le_rfl)))

theorem ent_comp_le (g : A → B) (f : c.Ω → A) : c.ent (g ∘ f) ≤ c.ent f :=
  c.ent_mono (fun _ _ ↦ congrArg g)

theorem ent_comp_eq {g : A → B} (h : Function.Injective g) (f : c.Ω → A) :
    c.ent (g ∘ f) = c.ent f :=
  le_antisymm (c.ent_comp_le g f) (c.ent_mono (fun _ _ e ↦ h e))

@[simp] theorem ent_const (x : A) : c.ent (fun _ ↦ x) = 0 :=
  c.Q_eq_zero _ _ (Test.exact_le.mpr (fun _ _ _ ↦ rfl))

theorem ent_inj {f : c.Ω → A} (h : Function.Injective f) :
    c.ent f = ∑ i, F.e (c.desk i) := by
  rw [ent, c.Q_exact_inj _ 0 (fun _ ↦ zero_le_one) h]
  simp

@[simp] theorem ent_id : c.ent id = ∑ i, F.e (c.desk i) := c.ent_inj Function.injective_id

theorem ent_le (f : c.Ω → A) : c.ent f ≤ ∑ i, F.e (c.desk i) :=
  (c.ent_comp_le f id).trans (c.ent_id.le)

theorem Q_pair (f : c.Ω → A) (g : c.Ω → B) (d) :
    c.Q v s (.exact d (fun x ↦ (f x, g x))) =
      c.Q v s (.exact d f + .exact d g) := by
  apply le_antisymm
  · exact c.Q_mono v s (Test.exact_le.mpr (fun _ _ a ↦ Prod.ext
      (a.eq Test.fst_le) (a.eq Test.snd_le)))
  · apply c.Q_mono
    exact Test.add_le.mpr
      ⟨Test.exact_le.mpr (fun _ _ a ↦ congrArg Prod.fst (a.eq le_rfl)),
       Test.exact_le.mpr (fun _ _ a ↦ congrArg Prod.snd (a.eq le_rfl))⟩

theorem ent_pair_le (f : c.Ω → A) (g : c.Ω → B) :
    c.ent (fun x ↦ (f x, g x)) ≤ c.ent f + c.ent g := by
  rw [ent, c.Q_pair, ← one_mul (c.ent g)]
  refine c.Q_add_le _ _ _ le_rfl zero_le_one ?_
  exact (c.le_reveals (d := 0) (fun _ ↦ le_rfl) (by simp)).trans Test.snd_le

omit [Laws F] in
theorem zero_prod : (0 : (c.prod c').I → ℝ) = Sum.elim (0 : c.I → ℝ) (0 : c'.I → ℝ) := by
  funext i; cases i <;> rfl

theorem ent_prod_fst (f : c.Ω → A) :
    (c.prod c').ent (fun p ↦ f p.1) = c.ent f := by
  rw [ent, zero_prod c c']
  exact c.Q_prod_fst c' none 0 0 (.exact 1 f)

theorem ent_prod_snd (g : c'.Ω → B) :
    (c.prod c').ent (fun p ↦ g p.2) = c'.ent g := by
  rw [ent, zero_prod c c']
  exact c.Q_prod_snd c' none 0 0 (.exact 1 g)

theorem ent_prod (f : c.Ω → A) (g : c'.Ω → B) :
    (c.prod c').ent (fun p ↦ (f p.1, g p.2)) = c.ent f + c'.ent g := by
  rw [ent, zero_prod c c', Q_pair]
  exact Laws.prod c c' none 0 0 (.exact 1 f) (.exact 1 g)

theorem ent_triangular [AddCommGroup A] (f : c.Ω → A) (g : c'.Ω → A) (u : c'.Ω → B) :
    c.ent f + c'.ent u ≤ (c.prod c').ent (fun p ↦ (f p.1 + g p.2, u p.2)) := by
  unfold ent
  rw [zero_prod c c', Q_pair]
  exact c.Q_triangular c' none 0 0 (Test.additive_exact_id (d := 1)) f g (.exact 1 u)

end Ctx

theorem Packet.ent {F : Flow} [Laws F] {A} (p : Packet F A) :
    (Ctx.single p.desk).ent p.signal = F.e p.desk :=
  (Ctx.single p.desk).ent_comp_eq p.inj id

theorem e_nonneg (F : Flow) [Laws F] (d : F.Desk) : 0 ≤ F.e d := (Ctx.single d).ent_nonneg id

end OAI.NumberTheory.RankCircuits.Flow

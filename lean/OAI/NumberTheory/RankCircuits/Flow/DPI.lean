module

public import OAI.NumberTheory.RankCircuits.Flow.Motion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Ctx

variable {F : Flow} [Laws F] {A B : Type}
variable (c y x : Ctx F) (v : Option F.V)
variable (s : c.I → ℝ) (r : x.I → ℝ) {w d : ℝ}

theorem ent_assoc (f : (c.prod (y.prod x)).Ω → A) :
    ((c.prod y).prod x).ent (fun p ↦ f (p.1.1, p.1.2, p.2)) =
    (c.prod (y.prod x)).ent f := by
  exact Laws.reindex ((c.prod y).prod x) (c.prod (y.prod x))
    (Equiv.sumAssoc ..) (Equiv.prodAssoc ..)
    (by rintro ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> intro <;> rfl) none 0 (.exact 1 f)

private theorem charge_sum (w) :
    (∑ i : (c.prod x).I, ((Sum.elim s r i + w) -
      Sum.elim s (fun j ↦ r j + w) i) * F.e ((c.prod x).desk i)) =
    w * c.ent id := by
  rw [Fintype.sum_sum_type, ent_id, Finset.mul_sum]
  simp

/-- The masked motion estimate underlying DPI. It only involves a comparison
of tests, exact signal costs, and the ready operation. -/
theorem Q_mask (hw : 0 ≤ w) {t m : Test (F.ports v) (c.prod x).Ω} {f : (c.prod x).Ω → A}
    (hf : t + m ≤ Test.exact d f)
    (decode : (c.prod x).reveals (Sum.elim s r) ≤ m + (x.reveals r).pull Prod.snd)
    (free : m ≤ (c.prod x).reveals (Sum.elim s r)) :
    (c.prod x).Q v (Sum.elim s r) t ≤
    (c.prod x).Q v (Sum.elim s (fun j ↦ r j + w)) t +
      w * ((c.prod x).ent f - c.ent id) := by
  let a := Sum.elim s r
  let b := Sum.elim s (fun j ↦ r j + w)
  have old : a ≤ b := by
    rintro (_|_)
    · exact le_rfl
    · exact le_add_of_nonneg_right hw
  have adv : b ≤ fun i ↦ a i + w := by
    rintro (_|_)
    · exact le_add_of_nonneg_right hw
    · exact le_rfl
  have step := Test.shift_mono decode w
  rw [reveals_shift, Test.add_shift, Test.pull_shift, reveals_shift] at step

  rw [mul_sub, ← add_sub_assoc, le_sub_iff_add_le]
  calc
    _ = (c.prod x).Q v b (t.shift w + (c.prod x).reveals (fun i ↦ a i + w)) := by
      rw [Laws.ready _ _ adv, Q_shift, ← charge_sum c x s r]
    _ ≤ (c.prod x).Q v b ((t + m).shift w) := by
      apply Laws.mono
      dsimp [b]
      rw [Test.add_shift, reveals_prod]
      exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,
        step.trans (add_le_add Test.snd_le Test.snd_le)⟩
    _ ≤ (c.prod x).Q v b (t + m) + w * (c.prod x).ent f := by
      simpa using (c.prod x).Q_growth v b 0 hf hw
    _ = _ := by
      rw [(c.prod x).Q_add_eq v b
        (free.trans (((c.prod x).reveals_mono old).trans Test.snd_le))]

variable [AddCommGroup A] [AddCommGroup B]

/-- DPI. An independent spectator list c, a target y with injective signal f and
common start d, and a source x starting no earlier. If adding a signal of x to
f costs little in entropy, then adding its contribution in an experiment costing
any additive test, to depth at most d+w, raises cost by at most w times this entropy
increase. -/
theorem Q_dpi {f : y.Ω → A} (inj : Function.Injective f)
    (g : x.Ω → A) (k : c.Ω → B) (l : A →+ B)
    {t : Test (F.ports v) B} (add : t.Additive)
    (hw : 0 ≤ w) (bound : t.Bounded (d + w)) (start : ∀ j, d ≤ r j) :
    ((c.prod y).prod x).Q v (Sum.elim (Sum.elim s (fun _ ↦ d)) r)
      (t.pull (fun p ↦ (k p.1.1 + l (f p.1.2)) + l (g p.2))) ≤
    (c.prod y).Q v (Sum.elim s (fun _ ↦ d))
      (t.pull (fun p ↦ k p.1 + l (f p.2))) +
      w * ((y.prod x).ent (fun p ↦ f p.1 + g p.2) - y.ent f) := by
  let b := c.prod y
  let a := b.prod x
  let sb := Sum.elim s (fun _ : y.I ↦ d)
  let mix (p : a.Ω) := f p.1.2 + g p.2
  let joint (p : a.Ω) := (p.1.1, mix p)
  let p₁ (p : a.Ω) := p.1.1
  let p₂ (p : a.Ω) := p.1.2

  let C : Test (F.ports v) a.Ω := (c.reveals s).pull p₁
  let Y : Test (F.ports v) a.Ω := (y.reveals (fun _ ↦ d)).pull p₂
  let X : Test (F.ports v) a.Ω := (x.reveals r).pull Prod.snd
  let mask := C + Test.exact d mix
  have rev : a.reveals (Sum.elim sb r) = C + Y + X := by
    unfold a b sb
    rw [reveals_prod, reveals_prod, Test.add_pull, Test.pull_pull, Test.pull_pull]
    rfl
  have knowX : Test.exact d Prod.snd ≤ X :=
    Test.pull_mono (x.exact_id_le_reveals start) Prod.snd
  have knowY : Test.exact d p₂ ≤ Y :=
    Test.pull_mono (y.exact_id_le_reveals (fun _ ↦ le_rfl)) p₂
  have decode : a.reveals (Sum.elim sb r) ≤ mask + X := by
    rw [rev]
    refine Test.add_le.mpr ⟨Test.add_le.mpr
      ⟨Test.fst_le.trans Test.fst_le, ?_⟩, Test.snd_le⟩
    apply (y.reveals_bounded (d := d) (fun _ ↦ le_rfl)).pull_le
    intro p q h
    have hx : p.2 = q.2 := h.eq (knowX.trans Test.snd_le)
    have hm : mix p = mix q := h.eq (Test.snd_le.trans Test.fst_le)
    unfold mix at hm
    rw [hx] at hm
    exact inj (add_right_cancel hm)
  have free : mask ≤ a.reveals (Sum.elim sb r) := by
    rw [rev]
    exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le, Test.exact_le.mpr fun _ _ h ↦

      congrArg₂ (· + ·)
        (congrArg f (h.eq ((knowY.trans Test.snd_le).trans Test.fst_le)))
        (congrArg g (h.eq (knowX.trans Test.snd_le)))⟩
  let h₀ (p : b.Ω) := k p.1 + l (f p.2)
  let T := t.pull (fun p : a.Ω ↦ h₀ p.1 + l (g p.2))
  obtain ⟨u, hu⟩ := (c.reveals (P := F.ports v) s).exists_bounded
  let e := max (d + w) u
  have read : T + mask ≤ Test.exact e joint := by
    refine Test.add_le.mpr ⟨?_, Test.add_le.mpr ⟨?_, ?_⟩⟩
    · apply (bound.mono (le_max_left ..)).pull_le
      intro p q h
      have hj := h.eq (f := joint) le_rfl
      change h₀ p.1 + l (g p.2) = h₀ q.1 + l (g q.2)
      simpa [joint, mix, h₀, add_assoc] using congrArg (fun z ↦ k z.1 + l z.2) hj
    · exact (hu.mono (le_max_right ..)).pull_le
        (fun _ _ h ↦ congrArg (fun p : c.Ω × A ↦ p.1) (h.eq (f := joint) le_rfl))
    · refine (Test.exact_mono (show d ≤ e from
        (le_add_of_nonneg_right hw).trans (le_max_left ..))).trans ?_
      exact Test.exact_le.mpr fun _ _ h ↦ congrArg Prod.snd (h.eq (f := joint) le_rfl)

  have ej : a.ent joint = c.ent id + (y.prod x).ent (fun p ↦ f p.1 + g p.2) :=
    (c.ent_assoc y x (fun p ↦ (p.1, f p.2.1 + g p.2.2))).trans
      (c.ent_prod (y.prod x) id (fun p ↦ f p.1 + g p.2))
  have eb : b.ent id = c.ent id + y.ent f := by
    rw [show y.ent f = y.ent id from y.ent_comp_eq inj id]
    exact c.ent_prod y id id
  have qt : a.Q v (Sum.elim sb (fun j ↦ r j + w)) T = b.Q v sb (t.pull h₀) := by
    have h := b.Q_free_snd x v sb (fun j ↦ r j + w) add h₀ (fun z ↦ l (g z))
      bound (fun j ↦ add_le_add_left (start j) _) 0
    rw [Test.zero_pull, add_zero, Q_zero, add_zero] at h
    exact h
  have step := b.Q_mask x v sb r hw read decode free
  rw [ej, eb, add_sub_add_left_eq_sub, qt] at step
  exact step

end OAI.NumberTheory.RankCircuits.Flow.Ctx

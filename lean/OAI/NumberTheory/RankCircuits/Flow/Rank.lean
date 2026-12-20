module

public import OAI.NumberTheory.RankCircuits.Flow.Deck
public import OAI.NumberTheory.RankCircuits.Flow.DPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Deck

variable {F : Flow} {A B C : Type}

/-- Cost in flow v of test t. -/
def rank (x : Deck F A) (v) (t : Test (F.ports v) A) : ℝ :=
  let p := Quot.out x
  p.ctx.Q v p.start (t.pull p.signal)

def ent (x : Deck F A) : ℝ :=
  (x.retime (fun _ ↦ 0)).rank none (.exact 1 id)

/-- A presentation from a common start and with an injective signal. -/
def FullAt (x : Deck F A) (d : ℝ) : Prop :=
  ∃ (c : F.Ctx) (f : c.Ω → A), Function.Injective f ∧ x = mk c (fun _ ↦ d) f

def StartsGE (x : Deck F A) (d : ℝ) : Prop :=
  ∃ (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A), (∀ i, d ≤ s i) ∧ x = mk c s f

variable {d r : ℝ}

theorem FullAt.startsGE {x : Deck F A} (h : x.FullAt d) : x.StartsGE d := by
  obtain ⟨c, f, _, rfl⟩ := h
  exact ⟨c, _, f, fun _ ↦ le_rfl, rfl⟩

theorem FullAt.prod {x : Deck F A} {y : Deck F B} (h : x.FullAt d) (k : y.FullAt d) :
    (x.prod y).FullAt d := by
  obtain ⟨c, f, hi, rfl⟩ := h
  obtain ⟨c', g, ki, rfl⟩ := k
  refine ⟨c.prod c', (fun p ↦ (f p.1, g p.2)), ?_, ?_⟩
  · exact fun _ _ e ↦ Prod.ext (hi (congrArg Prod.fst e)) (ki (congrArg Prod.snd e))
  · rw [prod_mk]
    congr 1
    funext i; cases i <;> rfl

theorem FullAt.retime {x : Deck F A} (h : x.FullAt d) (g) :
    (x.retime g).FullAt (g d) := by
  obtain ⟨c, f, hi, rfl⟩ := h
  exact ⟨c, f, hi, rfl⟩

theorem StartsGE.mono {x : Deck F A} (h : x.StartsGE d) (l : r ≤ d) :
    x.StartsGE r := by
  obtain ⟨c, s, f, hi, rfl⟩ := h
  exact ⟨c, s, f, fun i ↦ l.trans (hi i), rfl⟩

theorem startsGE_reset (x : Deck F A) (d) :
    (x.retime (fun _ ↦ d)).StartsGE d := by
  induction x using induction with
  | mk c s f => exact ⟨c, (fun _ ↦ d), f, (fun _ ↦ le_rfl), rfl⟩

variable [Laws F] (x : Deck F A) (y : Deck F B) (v : Option F.V)

theorem rank_mk (c : F.Ctx) (s) (f : c.Ω → A) (t) :
    (mk c s f).rank v t = c.Q v s (t.pull f) := by
  let R : Var F A → ℝ := fun p ↦ p.ctx.Q v p.start (t.pull p.signal)
  have respect : ∀ a b, a.Rel b → R a = R b := by
    unfold R
    intro _ _ h
    cases h with
    | @reindex c c' s s' f f' i j hi hj hs hf =>
      dsimp
      rw [show s = s' ∘ i from funext hs, show f = f' ∘ j from funext hf, ← Test.pull_pull]
      exact Laws.reindex c c' i j hi hj v s' _
    | drop d d' s s' f =>
      dsimp
      rw [← Test.pull_pull, Ctx.Q_prod_fst]
  exact congrArg (Quot.lift R respect) (Quot.out_eq (mk c s f))

theorem ent_mk (c : F.Ctx) (s) (f : c.Ω → A) :
    (mk c s f).ent = c.ent f := by
  rw [ent, retime_mk, rank_mk]
  rfl

theorem rank_nonneg (t) : 0 ≤ x.rank v t := Ctx.Q_nonneg ..

@[simp] theorem rank_empty : x.rank v 0 = 0 := Ctx.Q_zero ..

theorem rank_mono {t u} (h : t ≤ u) : x.rank v t ≤ x.rank v u :=
  Ctx.Q_mono _ _ _ (Test.pull_mono h _)

@[simp] theorem rank_push (g : A → B) (t) :
    (x.push g).rank v t = x.rank v (t.pull g) := by
  induction x using induction; rw [push_mk, rank_mk, rank_mk, Test.pull_pull]

@[simp] theorem rank_point (a : A) (t) :
    (point a : Deck F A).rank v t = 0 := by
  rw [point, rank_mk]
  exact Ctx.Q_eq_zero _ _ _ (Test.pull_const ..)

theorem rank_shift (t) (d) :
    (x.retime (· + d)).rank v (t.shift d) = x.rank v t := by
  induction x using induction with
  | mk c s f =>
    rw [retime_mk, rank_mk, rank_mk, ← Test.pull_shift]
    exact c.Q_shift v s _ d

theorem rank_prod (t : Test (F.ports v) A) (u : Test (F.ports v) B) :
    (x.prod y).rank v (t.pull Prod.fst + u.pull Prod.snd) =
      x.rank v t + y.rank v u := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := y.exists_mk
  rw [prod_mk, rank_mk, rank_mk, rank_mk, ← Laws.prod]
  rw [Test.add_pull, Test.pull_pull, Test.pull_pull, Test.pull_pull, Test.pull_pull]
  rfl

theorem FullAt.rank_exact {x : Deck F A} (h : x.FullAt d) (l : d ≤ r) :
    x.rank v (.exact r id) = (r - d) * x.ent := by
  obtain ⟨c, f, hi, rfl⟩ := h
  rw [rank_mk, ent_mk, c.ent_inj hi, Finset.mul_sum]
  exact c.Q_exact_inj v (fun _ ↦ d) (fun _ ↦ l) hi

theorem StartsGE.rank_zero {x : Deck F A} (h : x.StartsGE d)
    {t : Test (F.ports v) A} (b : t.Bounded d) :
    x.rank v t = 0 := by
  obtain ⟨c, s, f, hi, rfl⟩ := h
  rw [rank_mk]
  exact c.Q_eq_zero _ _ (c.le_reveals hi (Test.bounded_pull.mpr b))

theorem StartsGE.rank_le {x : Deck F A} (h : x.StartsGE d)
    {t : Test (F.ports v) A} (l : d ≤ r) (b : t.Bounded r) :
    x.rank v t ≤ (r - d) * x.ent := by
  obtain ⟨c, s, f, hi, rfl⟩ := h
  rw [rank_mk, ent_mk]
  have b₁ : t.pull f ≤ Test.exact r f := b.pull_le (Test.exact_le.mp le_rfl)
  have b₂ : ((t.pull f).shift (-(r - d))).Bounded d := by
    simpa using (((Test.bounded_pull (f := f)).mpr b).shift (-(r - d)))
  simpa using c.Q_add_le v s 0 b₁ (sub_nonneg.mpr l)
    ((c.le_reveals hi b₂).trans Test.snd_le)

theorem ent_nonneg : 0 ≤ x.ent := rank_nonneg ..

theorem ent_le_log : x.ent ≤ Real.log (Nat.card x.support) := by
  induction x using induction
  rw [ent_mk, support_mk]
  exact Laws.size ..

omit [Laws F] in
@[simp] theorem ent_retime (g) : (x.retime g).ent = x.ent := by
  rw [ent, ent, retime_retime]; rfl

@[simp] theorem ent_point (a : A) : (point a : Deck F A).ent = 0 := by simp [ent]

theorem ent_push_le (f : A → B) : (x.push f).ent ≤ x.ent := by
  induction x using induction
  rw [push_mk, ent_mk, ent_mk]
  exact Ctx.ent_comp_le ..

theorem ent_push_eq {f : A → B} (h : Function.Injective f) : (x.push f).ent = x.ent := by
  induction x using induction
  rw [push_mk, ent_mk, ent_mk]
  exact Ctx.ent_comp_eq _ h _

@[simp] theorem ent_prod : (x.prod y).ent = x.ent + y.ent := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := y.exists_mk
  rw [prod_mk, ent_mk, ent_mk, ent_mk]
  exact c.ent_prod c' f g

theorem ent_pair_le (x : Deck F (A × B)) :
    x.ent ≤ (x.push Prod.fst).ent + (x.push Prod.snd).ent := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  rw [ent_mk, push_mk, push_mk, ent_mk, ent_mk]
  exact c.ent_pair_le (Prod.fst ∘ f) (Prod.snd ∘ f)

/-! Rank in abelian groups -/

variable [AddCommGroup A] [AddCommGroup B]

theorem rank_map (f : A →+ B) (t) :
    (x.map f).rank v t = x.rank v (t.pull f) :=
  x.rank_push v f t

@[simp] theorem rank_zero (t) : (0 : Deck F A).rank v t = 0 := rank_point ..

theorem rank_triangular (z : Deck F (A × B))
    {t : Test (F.ports v) A} (h : t.Additive) (u : Test (F.ports v) B) :
    x.rank v t + (z.map (.snd ..)).rank v u ≤
    (x.map (.inl ..) + z).rank v (t.pull Prod.fst + u.pull Prod.snd) := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, rank_mk, rank_mk, rank_mk,
    Test.add_pull, Test.pull_pull, Test.pull_pull]
  have l := c.Q_triangular c' v s s' h f (Prod.fst ∘ g) (u.pull (Prod.snd ∘ g))
  rw [Test.pull_pull] at l
  simpa [Function.comp_def] using l

theorem rank_le_add (z : Deck F A) {t : Test (F.ports v) A} (h : t.Additive) :
    x.rank v t ≤ (x + z).rank v t := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := z.exists_mk
  rw [add_mk, rank_mk, rank_mk]
  exact c.Q_delete c' v s s' h f g

/-- Quantitative DPI, with spectator b. -/
theorem dpi (v : Option F.V) {y x : Deck F A} (hy : y.FullAt d) (hx : x.StartsGE d)
    (b : Deck F B) (f : A →+ B) {t : Test (F.ports v) B} (add : t.Additive)
    {w : ℝ} (hw : 0 ≤ w) (bound : t.Bounded (d + w)) :
    (b + y.map f + x.map f).rank v t ≤
      (b + y.map f).rank v t + w * ((y + x).ent - y.ent) := by
  obtain ⟨c, s, k, rfl⟩ := b.exists_mk
  obtain ⟨cy, i, hi, rfl⟩ := hy
  obtain ⟨cx, r, g, hr, rfl⟩ := hx
  simp only [map_mk, add_mk, rank_mk, ent_mk]
  exact c.Q_dpi cy cx v s r hi g k f add hw bound hr

theorem dpi' (v : Option F.V) {y x : Deck F A} (hy : y.FullAt d) (hx : x.StartsGE d)
    {t : Test (F.ports v) A} (add : t.Additive)
    {w : ℝ} (hw : 0 ≤ w) (bound : t.Bounded (d + w)) :
    x.rank v t ≤ y.rank v t + w * ((y + x).ent - y.ent) := by
  refine (x.rank_le_add v y add).trans ?_
  rw [add_comm x y]
  simpa using dpi v hy hx 0 (.id A) add hw bound

/-- Untimed fullness. -/
def Full (x : Deck F A) : Prop := (x.retime (fun _ ↦ 0)).FullAt 0

omit [Laws F] [AddCommGroup A] in
theorem FullAt.full {x : Deck F A} (h : x.FullAt d) : x.Full :=
  h.retime _

omit [Laws F] [AddCommGroup A] in
theorem Full.reset {x : Deck F A} (h : x.Full) (d) : (x.retime (fun _ ↦ d)).FullAt d := by
  have k := FullAt.retime h (fun _ ↦ d)
  rw [retime_retime] at k
  exact k

omit [Laws F] [AddCommGroup A] [AddCommGroup B] in
theorem Full.prod {x : Deck F A} {y : Deck F B} (h : x.Full) (k : y.Full) :
    (x.prod y).Full := by
  rw [Full, retime_prod]
  exact FullAt.prod h k

theorem Full.ent_dpi {y : Deck F A} (h : y.Full)
    (x : Deck F A) (b : Deck F B) (f : A →+ B) :
    (b + y.map f + x.map f).ent ≤
      (b + y.map f).ent + ((y + x).ent - y.ent) := by
  have l := dpi none h (x.startsGE_reset 0) (b.retime (fun _ ↦ 0)) f
    (Test.additive_exact_id (d := 1)) zero_le_one (by simp)
  rw [← retime_map, ← retime_map, ← retime_add, ← retime_add, one_mul,
    ← retime_add, ent_retime, ent_retime] at l
  exact l

/-! Entropy and convolution -/

theorem ent_map_le (f : A →+ B) : (x.map f).ent ≤ x.ent := x.ent_push_le f
theorem ent_map_eq {f : A →+ B} (h : Function.Injective f) : (x.map f).ent = x.ent :=
  x.ent_push_eq h

@[simp] theorem ent_zero : (0 : Deck F A).ent = 0 := ent_point _
@[simp] theorem ent_flip : x.flip.ent = x.ent :=
  x.ent_map_eq (f := -AddMonoidHom.id A) neg_injective

theorem ent_le_add (z : Deck F A) : x.ent ≤ (x + z).ent := by
  rw [ent, ent, retime_add]
  exact rank_le_add _ _ _ Test.additive_exact_id

theorem ent_le_add' (z : Deck F A) : z.ent ≤ (x + z).ent := by
  rw [add_comm]
  exact z.ent_le_add x

theorem ent_add_le (z : Deck F A) : (x + z).ent ≤ x.ent + z.ent :=
  ((x.prod z).ent_push_le (fun p ↦ p.1 + p.2)).trans (ent_prod ..).le

theorem ent_nsmul_le (n : ℕ) : (n • x).ent ≤ n * x.ent := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (ent_add_le ..).trans (add_le_add_left ih _)

theorem ent_fst_snd (z : Deck F (A × B)) :
    z.ent ≤ (z.map (.fst ..)).ent + (z.map (.snd ..)).ent :=
  z.ent_pair_le

theorem ent_triangular (z : Deck F (A × B)) :
    x.ent + (z.map (.snd ..)).ent ≤ (x.map (.inl ..) + z).ent := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, ent_mk, ent_mk, ent_mk]
  simpa [Function.comp_def, Prod.add_def] using
    c.ent_triangular c' f (Prod.fst ∘ g) (Prod.snd ∘ g)

private theorem ent_shear (z : Deck F (A × B)) (f : A →+ B) :
    z.ent ≤ (z.map (.fst ..)).ent +
      (z.map (.snd .. - f.comp (.fst ..))).ent := by
  let g : A × B →+ A × B :=
    (AddMonoidHom.fst ..).prod (AddMonoidHom.snd .. - f.comp (.fst ..))
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    change (a, b - f a) = (c, d - f c) at h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    simp_all
  nth_rw 1 [← z.ent_map_eq inj]
  have l := (z.map g).ent_fst_snd
  rw [map_map, map_map] at l
  exact l

/-- Key mixed Ruzsa inequality, entropy of independent sum.
No fullness or grading. -/
theorem ruzsa_map (x z : Deck F A) (b : Deck F B) (f : A →+ B) :
    x.ent + (z.map f + b).ent ≤
      (x + z).ent + ((x.map f).flip + b).ent := by

  let i := AddMonoidHom.inl A B
  let j := AddMonoidHom.inr A B
  let k := (AddMonoidHom.id A).prod f
  let r := AddMonoidHom.snd A B - f.comp (.fst ..)
  let p := z.map k + b.map j
  have l := (x.ent_triangular p).trans ((x.map i + p).ent_shear f)
  have s : p.map (.snd ..) = z.map f + b := by
    unfold p
    rw [add_map, map_map, map_map]
    exact congrArg (z.map f + ·) b.map_id
  have h : (x.map i + p).map (.fst ..) = x + z := by
    unfold p
    rw [add_map, add_map, map_map, map_map, map_map]
    change x.map (.id A) + (z.map (.id A) + b.map 0) = _
    simp
  have hr : (x.map i + p).map r = (x.map f).flip + b := by
    unfold p
    rw [add_map, add_map, map_map, map_map, map_map]
    rw [show r.comp i = -f by ext; simp [r, i],
        show r.comp k = 0 by ext; simp [r, k],
        show r.comp j = .id B by ext; simp [r, j]]
    rw [map_opposite, map_bot, map_id, zero_add]
  rw [s, h, hr] at l
  exact l
theorem ent_change (x z : Deck F A) (f : A →+ B) :
    x.ent + (z.map f).ent ≤ (x + z).ent + (x.map f).ent := by
  simpa using ruzsa_map x z 0 f

theorem ruzsa (x z w : Deck F A) :
    x.ent + (z + w).ent ≤ (x + z).ent + (x.flip + w).ent := by
  simpa using ruzsa_map x z w (.id A)

/-- The entropy doubling defect. -/
def defect (x : Deck F A) : ℝ := (x + x).ent - x.ent

theorem defect_nonneg : 0 ≤ x.defect := sub_nonneg.mpr (x.ent_le_add x)
theorem defect_le : x.defect ≤ x.ent := sub_le_comm.mpr (by linarith [x.ent_add_le x])

theorem ent_add_flip : (x + x.flip).ent ≤ x.ent + 2 * x.defect := by
  have h := ruzsa x x x.flip
  rw [← flip_add, ent_flip] at h
  unfold defect
  linarith

@[simp] theorem defect_prod : (x.prod y).defect = x.defect + y.defect := by
  unfold defect
  rw [← add_prod, ent_prod, ent_prod]
  ring

omit [Laws F] in
theorem StartsGE.map {x : Deck F A} (h : x.StartsGE d) (f : A →+ B) :
    (x.map f).StartsGE d := by
  obtain ⟨c, s, g, hs, rfl⟩ := h
  exact ⟨c, s, f ∘ g, hs, rfl⟩

omit [Laws F] in
theorem prod_coprod [AddCommGroup C] (f : A →+ C) (g : B →+ C) :
    (x.prod y).map (f.coprod g) = x.map f + y.map g := by
  rw [prod_eq, add_map, map_map, map_map,
    AddMonoidHom.coprod_comp_inl, AddMonoidHom.coprod_comp_inr]

def antidiag (A : Type) [AddCommGroup A] : A →+ A × A :=
  (AddMonoidHom.id _).prod (-AddMonoidHom.id _)

omit [Laws F] in
theorem coprod_antidiag (f g : A →+ B) :
    (f.coprod g).comp (antidiag A) = f - g := by
  ext; simp [antidiag, sub_eq_add_neg]

theorem fusion_excess :
    ((x.prod x) + x.map (antidiag A)).ent - (x.prod x).ent ≤ 3 * x.defect := by
  have h := ((x.prod x) + x.map (antidiag A)).ent_fst_snd
  rw [add_map, map_fst, map_map, add_map, map_snd, map_map] at h
  change _ ≤ (x + x.map (.id A)).ent + (x + x.flip).ent at h
  rw [map_id] at h
  rw [ent_prod]
  linarith [x.ent_add_flip, show x.defect = (x + x).ent - x.ent from rfl]

/-- Fusion: a third copy through the difference of the first two arrows
is absorbed up to a defect toll, even for probe tests. -/
theorem FullAt.rank_fusion {x : Deck F A} (h : x.FullAt d) (b : Deck F B)
    (f g : A →+ B) {t : Test (F.ports v) B} (add : t.Additive)
    {w : ℝ} (hw : 0 ≤ w) (bound : t.Bounded (d + w)) :
    (b + (x.map f + x.map g) + x.map (f - g)).rank v t ≤
      (b + (x.map f + x.map g)).rank v t + w * (3 * x.defect) := by
  have l := dpi v (h.prod h) (h.startsGE.map (antidiag A)) b (f.coprod g) add hw bound
  rw [prod_coprod, map_map, coprod_antidiag] at l
  exact l.trans (add_le_add_right (mul_le_mul_of_nonneg_left x.fusion_excess hw) _)

end OAI.NumberTheory.RankCircuits.Flow.Deck

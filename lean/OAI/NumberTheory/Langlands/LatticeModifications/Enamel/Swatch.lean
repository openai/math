module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Drift

/-!
# Token sizes at a legible tray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Finset

structure Fine (S : Scheme) (d : Draft) (T : Tray) : Prop where
  legible : S.Legible d T
  literal : ∀ t ∈ T.kit.tokens, S.tone t.addr.lane = .literal
  small : (dials d).beta + (dials d).z ≤ mesh d.n
  accurate : ∀ A ⊆ T.kit.tokens,
    A.width S.col ≤ S.net d A ∧ S.net d A < A.width S.col + mesh d.n

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {A : Tokens}

lemma ink_eq : ink S d t = (S.brush (dials d) t).badges := by
  rw [ink, Scheme.base, Scheme.dust, singleton_biUnion, singleton_biUnion, Brush.badges]

lemma base_subset_iff (S : Scheme) (d : Draft) (A B : Tokens) :
    S.base d A ⊆ S.base d B ↔ A ⊆ B := by
  refine ⟨?_, fun h => biUnion_subset_biUnion_of_subset_left _ h⟩
  intro h t ht
  obtain ⟨x, hx⟩ := (S.brush (dials d) t).paid_ne
  obtain ⟨u, hu, hx'⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨t, ht, hx⟩))
  have : t = u := Brush.token_eq (Brush.paid_sub hx) (Brush.paid_sub hx')
  exact this ▸ hu

lemma weight_width {Y : Badges} (h : ∀ x ∈ Y, x.col = S.col) :
    weight Y = S.width Y :=
  sum_congr rfl fun x hx => by rw [Badge.width, ite_eq_left (h x hx)]

private lemma const_weight {Y : Badges} {q : ℚ} (h : ∀ x ∈ Y, x.q = q) :
    weight Y = Y.card * q := by
  rw [weight, sum_congr rfl h, sum_const, nsmul_eq_mul]

/-- Legacy dust: one faster chip plus single-chip grains. -/
structure Vintage (h : Dials) (Y : Badges) (G : Finset Badges) : Prop where
  paid : ∃ x, Y = {x} ∧ x.q = h.beta
  grains : G.card = h.v.val
  size : ∀ g ∈ G, ∃ x, g = {x} ∧ x.q = (h.v.val : ℚ)⁻¹
  faster : ∀ x ∈ Y, ∀ g ∈ G, ∀ y ∈ g, x.exp < y.exp

def archive (S : Scheme) (d : Draft) (t : Token) (Y : Badges) (G : Finset Badges) : Prop :=
  match t.kind with
  | .step _ =>
    t.width S.col = mesh d.n ∧ G = ∅ ∧
    ∃ x, Y = {x} ∧ x.q = (dials d).step (S.tone t.addr.lane)
  | .mark .. =>
    t.width S.col = 0 ∧ G = ∅ ∧ Y = {S.tag d t} ∧ (S.tag d t).q = thin d.n
  | .dust _ =>
    t.width S.col = -1 ∧ Vintage (dials d) Y G

private lemma faster (b : Brush) :
    ∀ x ∈ b.paid, ∀ g ∈ b.grains, ∀ y ∈ g, x.exp < y.exp := by
  intro x hx g hg y hy
  obtain ⟨_, _, rfl⟩ := mem_image.mp hx
  obtain ⟨_, _, rfl⟩ := mem_image.mp hg
  obtain ⟨_, _, rfl⟩ := mem_image.mp hy
  rw [Request.exp_lt]
  simp [Brush.plus, Brush.minus, Request.priority, Prod.Lex.lt_iff]

private lemma vintage {b : Brush} {h : Dials} (v : b.p.Valid)
    (e : b.p = Scheme.oldDust h) : Vintage h b.paid b.grains := by
  refine ⟨⟨(b.plus 0).badge, ?_, ?_⟩, ?_, ?_, faster b⟩
  · simp [Brush.paid, e, Scheme.oldDust]
  · rw [Brush.plus_q v, e]
    rfl
  · rw [Brush.grains, card_image_of_injective _ b.grain_inj, card_range, e]
    rfl
  · intro g hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    refine ⟨(b.minus i 0).badge, ?_, ?_⟩
    · simp [Brush.grain, e, Scheme.oldDust]
    · rw [Brush.minus_q v, e]
      rfl

private lemma parcel {b : Brush} {h : Dials} (v : b.p.Valid) (e : b.p = S.literalDust h) :
    Parcel S h b.paid b.grains := by
  have count : b.paid.card = 4 * h.M := by
    rw [Brush.paid, card_image_of_injective _ b.plus_inj, card_range, e]
    exact S.literal_count h
  have conf : ∀ x ∈ b.paid, x.q = h.z / 4 := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx
    rw [Brush.plus_q v, e]
    rfl
  have grains : b.grains.card = 2 * h.M := by
    rw [Brush.grains, card_image_of_injective _ b.grain_inj, card_range, e]
    rfl
  have scale (g) (hg : g ∈ b.grains) :
      g.card = S.fan.val ∧ (∀ x ∈ g, x.q = h.z) ∧ weight g / S.fan.val = h.z := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    have all : ∀ x ∈ b.grain i, x.q = h.z := by
      intro x hx
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx
      rw [Brush.minus_q v, e]
      rfl
    have card : (b.grain i).card = S.fan.val := by
      rw [Brush.grain, card_image_iff.mpr ?_, card_range, e]
      · rfl
      · intro j hj k hk he
        exact (b.minus_eq (mem_range.mp hj) (mem_range.mp hk) he).2
    refine ⟨card, all, ?_⟩
    rw [const_weight all, card]
    field_simp
  refine ⟨count, conf, grains, scale, ?_, ?_, ?_⟩
  · have pos : 0 < (h.M : ℚ) := Nat.cast_pos.mpr h.M_pos
    constructor
    · rw [const_weight conf, count, Dials.z, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    · rw [sum_congr rfl (fun g hg => (scale g hg).2.2),
        sum_const, nsmul_eq_mul, grains, Dials.z, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
  · intro g hg g' hg' n
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    obtain ⟨j, _, rfl⟩ := mem_image.mp hg'
    exact b.grain_disjoint (fun h => n (congrArg _ h))
  · exact faster b

private lemma coin {b : Brush} {q : ℚ} (v : b.p.Valid)
    (e : b.p = { head := q, w := 1 }) :
    b.grains = ∅ ∧ b.paid = {(b.plus 0).badge} ∧ (b.plus 0).badge.q = q := by
  constructor
  · simp [Brush.grains, e]
  constructor
  · simp [Brush.paid, e]
  rw [Brush.plus_q v, e]

/-- Mixed unary factor formats. -/
theorem imprint (L : S.Legible d T) (a : t ∈ T.kit.tokens) :
    (∀ g ∈ S.dust d {t}, S.arity g = if S.tone t.addr.lane = .literal then S.fan else 1) ∧
    (if S.tone t.addr.lane = .literal then stamp S d t else archive S d t)
      (S.base d {t}) (S.dust d {t}) := by
  rw [Scheme.dust, Scheme.base, singleton_biUnion, singleton_biUnion]
  constructor
  · intro g hg
    obtain ⟨_, hi, rfl⟩ := mem_image.mp hg
    simp only [Scheme.arity, Scheme.grain_color (mem_range.mp hi)]
  have v := S.valid (dials d) t
  split
  next lit =>
    unfold stamp
    cases e : t.kind with
    | step _ =>
      have p := coin (q := (dials d).enlarged) v (by simp [Scheme.brush, e, lit, Dials.step])
      exact ⟨L.step_width a e, p.1, _, p.2⟩
    | mark _ _ =>
      have p := coin (q := (dials d).z) v (by simp [Scheme.brush, e, lit])
      refine ⟨by simp [Token.width, e], p.1, ?_⟩
      rw [Scheme.tag, e]
      exact p.2
    | dust _ => exact ⟨L.width_dust a e, parcel v (by simp [Scheme.brush, e, lit])⟩
  next legacy =>
    unfold archive
    cases e : t.kind with
    | step _ =>
      have p := coin (q := (dials d).step (S.tone t.addr.lane)) v (by simp [Scheme.brush, e])
      exact ⟨L.step_width a e, p.1, _, p.2⟩
    | mark _ _ =>
      have p := coin (q := thin d.n) v (by simp [Scheme.brush, dials, e, legacy])
      refine ⟨by simp [Token.width, e], p.1, ?_⟩
      rw [Scheme.tag, e]
      exact p.2
    | dust _ => exact ⟨L.width_dust a e, vintage v (by simp [Scheme.brush, e, legacy])⟩

namespace Fine

variable (f : Fine S d T)
include f

private lemma issue (a : t ∈ T.kit.tokens) :
    stamp S d t (S.brush (dials d) t).paid (S.brush (dials d) t).grains := by
  simpa [f.literal _ a, Scheme.base, Scheme.dust] using (imprint f.legible a).2

private lemma knobs :
    0 < (dials d).z ∧ (dials d).z ≤ mesh d.n ∧
    mesh d.n ≤ (dials d).enlarged ∧ (dials d).enlarged ≤ 2 * mesh d.n := by
  have bp := (dials d).beta_pos
  refine ⟨(dials d).z_pos, (le_add_of_nonneg_left bp.le).trans f.small,
    (le_add_of_nonneg_right bp.le).trans (dials d).enlarged_lo,
    (dials d).enlarged_hi.trans ?_⟩
  rw [two_mul, add_assoc]
  exact add_le_add (le_refl _) f.small

private lemma grain_size (a : t ∈ T.kit.tokens) {g}
    (hg : g ∈ (S.brush (dials d) t).grains) :
    (∀ x ∈ g, x.q = (dials d).z) ∧ weight g ≤ delta S d := by
  have i := f.issue a
  unfold stamp at i
  split at i
  · exact (notMem_empty g (i.2.1 ▸ hg)).elim
  · exact (notMem_empty g (i.2.1 ▸ hg)).elim
  obtain ⟨card, q, -⟩ := i.2.size g hg
  refine ⟨q, ?_⟩
  rw [const_weight q, card]
  exact mul_le_mul (le_add_of_nonneg_left (by decide)) f.knobs.2.1 f.knobs.1.le (by positivity)

private lemma chip_bound (a : t ∈ T.kit.tokens) {x} (hx : x ∈ ink S d t) :
    x.col = S.col ∧ x.q ≤ delta S d := by
  rw [ink_eq] at hx
  refine ⟨Brush.col_eq hx, ?_⟩
  have hi : 2 * mesh d.n ≤ delta S d :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mesh_pos _).le
  have hz : (dials d).z ≤ delta S d := by
    rw [two_mul] at hi
    exact (f.knobs.2.1.trans (le_add_of_nonneg_right (mesh_pos _).le)).trans hi
  rcases mem_union.mp hx with h | h
  · have spec := f.issue a
    unfold stamp at spec
    split at spec
    · obtain ⟨y, e, w⟩ := spec.2.2
      rw [e] at h
      rw [mem_singleton.mp h, w]
      exact f.knobs.2.2.2.trans hi
    · rw [spec.2.2.1] at h
      rw [mem_singleton.mp h, spec.2.2.2]
      exact hz
    · rw [spec.2.quarters x h]
      exact (div_le_self f.knobs.1.le (by decide)).trans hz
  · obtain ⟨g, hg, m⟩ := mem_biUnion.mp h
    rw [(f.grain_size a hg).1 x m]
    exact hz

private lemma grain_info (a : A ⊆ T.kit.tokens) {g} (hg : g ∈ S.dust d A) :
    S.arity g = S.fan ∧ weight g ≤ delta S d ∧ weight g = S.width g := by
  obtain ⟨t, ht, h⟩ := mem_biUnion.mp hg
  refine ⟨?_, (f.grain_size (a ht) h).2,
    weight_width (fun _ k => Brush.col_eq (Brush.grains_sub h k))⟩
  obtain ⟨_, hi, rfl⟩ := mem_image.mp h
  rw [Scheme.arity, ite_eq_left ((Scheme.grain_color (mem_range.mp hi)).mpr
    (f.literal _ (a ht)))]

lemma debit_eq (a : A ⊆ T.kit.tokens) :
    ∑ g ∈ S.dust d A, weight g / S.fan.val = S.debit (S.dust d A) := by
  refine sum_congr rfl ?_
  intro g hg
  rw [(f.grain_info a hg).1, (f.grain_info a hg).2.2]

theorem receipt : Receipt S d T.kit.tokens where
  sizes := f.knobs
  issue t a := by
    rw [Scheme.base, Scheme.dust, singleton_biUnion, singleton_biUnion]
    exact f.issue a
  chips _ a _ := f.chip_bound a
  fresh _ _ _ _ n := by
    rw [ink_eq, ink_eq]
    exact Brush.fresh n
  grains _ a _ hg := ⟨(f.grain_info a hg).1, (f.grain_info a hg).2.1⟩
  width A a := by
    have e : weight (S.base d A) = S.width (S.base d A) :=
      weight_width (fun _ => Scheme.base_col)
    rw [net, e, f.debit_eq a]
    exact f.accurate A a

end Fine
end OAI.NumberTheory.Langlands.LatticeModifications.Enamel

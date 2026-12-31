module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.WingCore

/-!
# Passive meshes: simultaneous availability in one-slot ports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port

open CategoryTheory.Langlands

open Filter _root_.Topology FieldSetup ArchGrid Real

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type*}
  {r : Station I l y} {A : Badges}

lemma chip_side (x : Chip) (m : Micro) : Wide x m (x.side m) := by
  constructor
  · refine le_trans ?_ (x.side_lower m)
    rw [exp_le_exp, neg_le_neg_iff]
    exact rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num)
  · exact le_max_of_le_right (by linarith [x.side_pos m])

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

section

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]


/-- Mesh table for the passive chips. -/
structure Table (t : Port r A) (D : Vox R p C) (Q : Gears)
    (n : ℕ) (ε cost : ℝ) where
  δ : ℝ
  pos : 0 < δ
  lt : δ < 1
  trim : 1-ε ≤ ∏ _a : t.Rest, (1-δ)
  tray : t.Rest → Finset (Offset S.n F)
  inside (a) : ∀ g ∈ tray a, g ∈ (S.chartAt (r.x a.val).style).cube ((r.x a.val).side (t.m a.val))
  size : (∏ a, ((tray a).card : ℝ)) ≤ cost * t.wind Q
  flap (x : t.q.Pair) : x.Tier n → ∀ a : t.Rest,
    D.Flap Q (r.x a.val) (t.m a.val) ((r.x a.val).side (t.m a.val))
      δ (tray a) (x.site (t.side a.val)) (t.color a.val) (t.score a.val)

namespace Table

variable {t : Port r A} {D : Vox R p C} {Q : Gears} {n : ℕ} {ε cost : ℝ}
  (T : t.Table D Q n ε cost)

abbrev Entries := ∀ a : t.Rest, ↥(T.tray a)

lemma card : Fintype.card T.Entries ≤ cost * t.wind Q := by
  unfold Entries
  simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
  exact T.size

abbrev route (j : T.Entries) : t.Route := fun a => (j a).val

lemma allows (ok : S.OkLie) (j : T.Entries) {x : t.q.Pair} (hx : x.Tier n) :
    r.Allows A n t.i (t.land x (T.route j)) :=
  ⟨t.tier _ _ hx, t.inside _ _ ok (fun a => T.inside a _ (j a).property)⟩

end Table
end

variable {U : UFrame I} {f : Fleet R p}

private def Menu (f : Fleet R p) (r : Station I l y) (a : Badge) (k δ : ℝ)
    (n : ℕ) (i : I) : Prop :=
  let Q := f.gears S.chassis
  let ℓ := (r.x a).side (r.micro i a)
  ∀ (q : l.Quake), q.shape = y a.slot →
  ∃ ω : Finset (Offset S.n F),
    (∀ g ∈ ω, g ∈ (S.chartAt (r.x a).style).cube ℓ) ∧
    ω.card ≤ k * factor Q (r.x a) (r.micro i a) ℓ ∧
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
    ∀ x : q.Pair, x.Tier n →
      D.Flap Q (r.x a) (r.micro i a) ℓ δ ω
        (x.site ((r.s i).side a.col)) ((r.s i).color a.col) ((r.s i).score a)

private lemma menu (hf : f.Flaps l) (hr : r.Valid U A)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {t | Ordered p Y s t})
    (a : A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k > (0 : ℝ), ∀ n, ∀ᶠ i in U.f, Menu f r a k δ n i := by
  obtain ⟨k,hk,h⟩ := hf (r.x a) δ hδ
  refine ⟨k,hk,fun n => ?_⟩
  let B := max ‖r.s0.color a.val.col‖ |r.s0.score a| + 1
  have tc := hr.s.color a a.property
  have ts := (hr.s.score a a.property).abs
  have tord := tc.eventually ((open_ (y a.val.slot) (r.s0.side a.val.col)).mem_nhds
    (hr.strict a a.property))
  have tm : Tendsto (fun i => r.micro i a) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (hr.flight.big a a.property)
  filter_upwards [tm.eventually (h n B), tord, hr.s.side a a.property,
    (tc.norm.max ts).eventually (ge_mem_nhds (lt_add_one _))] with i hi ho hs hB
  intro q hq
  obtain ⟨ω, hw, hc, hh⟩ := hi _ (chip_side (r.x a) _)
  replace hB := max_le_iff.mp hB
  refine ⟨ω, hw, hc, ?_⟩
  intro C _ _ _ _ _ _ _ D hd x hx
  refine hh D hd x hx _ _ (subset_closure ?_) hB.1 _ hB.2
  rw [hq, hs]
  exact ho

/-- Uniform-in-tier budget for passive meshes. Same tray at every evaluation. -/
lemma common_table (hf : f.Flaps l) (hr : r.Valid U A)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {t | Ordered p Y s t})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cost > (0 : ℝ), ∀ n : ℕ,
    ∀ᶠ i in U.f, ∀ t : Port r A, t.i = i →
    ∃ tray : t.Rest → Finset (Offset S.n F),
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
    ∃ T : t.Table D (f.gears S.chassis) n ε cost, T.tray = tray := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b : A, 1-ε ≤ ∏ _a : {a : A // a ≠ b}, (1-δ) := by
    refine eventually_all.mpr fun b => ?_
    have hc : ContinuousAt (fun δ : ℝ => ∏ _a : {a : A // a ≠ b}, (1-δ)) 0 := by
      fun_prop
    exact hc.continuousWithinAt.eventually (le_mem_nhds (by simp [hε]))
  obtain ⟨δ,hδ,htrim⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ) < 1 from
    zero_lt_one))).and h).exists
  choose k hk hm using fun a => menu hf hr open_ a hδ.1
  let c (b : A) := ∏ a : {a : A // a ≠ b}, k a.val
  have hc (b) : 0 < c b := Finset.prod_pos fun _ _ => hk _
  refine ⟨(∑ b, c b) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => (hc _).le) zero_lt_one, fun n => ?_⟩
  filter_upwards [eventually_all.mpr (fun a => hm a n)] with i hi t ht
  subst i
  have hshape (a : A) : t.q.shape = y a.val.slot := congrArg y (t.slot a).symm
  choose tray inside size flap using fun a : t.Rest => hi a.val t.q (hshape a.val)
  refine ⟨tray, ?_⟩
  intro C _ _ _ _ _ _ _ D hD
  refine ⟨⟨δ, hδ.1, hδ.2, htrim t.lead, tray, inside, ?_, fun x hx a => flap a D hD x hx⟩, rfl⟩
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun a _ => size a)).trans ?_
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_ (t.wind_pos _).le
  exact (Finset.single_le_sum (fun b _ => (hc b).le)
    (Finset.mem_univ t.lead)).trans (le_add_of_nonneg_right zero_le_one)

/-- Uniform-in-tier budget for passive meshes. -/
lemma table (hf : f.Flaps l) (hr : r.Valid U A)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {t | Ordered p Y s t})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cost > (0 : ℝ), ∀ n : ℕ,
    ∀ᶠ i in U.f, ∀ t : Port r A, t.i = i →
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
    Nonempty (t.Table D (f.gears S.chassis) n ε cost) := by
  obtain ⟨cost,hc,h⟩ := common_table hf hr open_ hε
  refine ⟨cost,hc,fun n => ?_⟩
  filter_upwards [h n] with i hi t ht C _ _ _ _ _ _ _ D hD
  obtain ⟨_,h⟩ := hi t ht
  obtain ⟨T,-⟩ := h D hD
  exact ⟨T⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port

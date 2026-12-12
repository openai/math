module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology

theorem compact_eventually {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y, P i y := by
  have : ∀ᶠ z in l ×ˢ 𝓝ˢ (Set.univ : Set X), P z.1 z.2 := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ => ?_
    obtain ⟨U, hx, h⟩ := h x
    exact mem_prod_iff.mpr ⟨_, h, U, hx, fun _ hz => hz.1 _ hz.2⟩
  exact this.curry.mono fun _ hi y => hi.self_of_nhdsSet y (Set.mem_univ y)

theorem eventually_of_progressions {p : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ r : ℕ, ∀ᶠ n in atTop, p (d*n+r)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_all.mpr fun r : Fin d => h r)
  filter_upwards [eventually_ge_atTop (k*d)] with n hn
  simpa [Nat.div_add_mod] using hk (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn)
    ⟨n % d, Nat.mod_lt n hd⟩

theorem eventually_of_add {p : ℕ → Prop} (k : ℕ)
    (h : ∀ᶠ n in atTop, p (k+n)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨m, h⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (k+m)] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  exact h j (by omega)


variable {X Y S : Scheme.{0}} {L : X.Line}

theorem IsAmple.exists_unitOpen_le (h : L.IsAmple) {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ x ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h.exists_affine x
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨x, hx⟩ : U) (ht.mem_unitOpen.mpr hu)
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

/-- Pullback to a compact scheme along an immersion is ample. -/
theorem IsAmple.pull_immersion (h : L.IsAmple) (f : Y ⟶ X) [IsImmersion f] [CompactSpace Y] :
    (f.lineMap L).IsAmple where
  compactSpace := inferInstance
  exists_affine y := by
    have hy : f y ∈ f.coborderRange := by
      have : f y = (f.liftCoborder ≫ f.coborderRange.ι) y := by rw [f.liftCoborder_ι]
      rw [this]
      exact (f.liftCoborder y).property
    obtain ⟨d, hd, s, hs, hx, ha, hi⟩ := h.exists_unitOpen_le hy
    refine ⟨d, hd, f.rawMap s, ?_, (hs.mem_unitOpen.mp hx).map (f.mapOs y), ?_⟩
    · rw [← map_pow]; exact hs.pull f
    rw [← hs.preimage_unitOpen, ← f.liftCoborder_ι, Scheme.Hom.comp_preimage]
    apply IsAffineOpen.preimage
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion f.coborderRange.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    exact ha

variable {f : X ⟶ S}

theorem IsVeryAmple.isAmple [CompactSpace X] [IsAffine S] (h : L.IsVeryAmple f) :
    L.IsAmple := by
  obtain ⟨ι, _, g, _, e⟩ := h
  have : IsAffineHom (prod.snd : S ⨯ PSpace ι ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  apply IsAmple.of_isomorphic _ e
  rw [← prod.lift_snd f g, Scheme.Hom.comp_lineMap]
  exact ((PSpace.isAmple_O1 ι).pull_affine prod.snd).pull_immersion (prod.lift f g)

/-- Around a given point, all sufficiently high twists have a section
cutting out the *same* affine neighborhood. -/
theorem IsAmple.exists_eventually_unitOpen (h : L.IsAmple) (M : X.Line)
    {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx,hxW⟩,hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v : X.Rawˣ).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

theorem IsAmple.eventually_exists_unitOpen (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, ∃ s : X.Raw,
      (L^n * M).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s) := by
  have := h.compactSpace
  refine compact_eventually fun x => ?_
  obtain ⟨V, hx, ha, -, hv⟩ := h.exists_eventually_unitOpen M (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨V, V.isOpen.mem_nhds hx, hv.mono ?_⟩
  rintro _ ⟨s, hs, rfl⟩ y hy
  exact ⟨s, hs, hs.mem_unitOpen.mp hy, ha⟩

theorem IsAmple.eventually_globallyGenerated_mul (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, (L^n * M).GloballyGenerated :=
  (h.eventually_exists_unitOpen M).mono fun _ hn x =>
    let ⟨_, hs, hx, _⟩ := hn x
    ⟨_, hs, hx⟩

theorem IsAmple.eventually_globallyGenerated (h : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, (L^n).GloballyGenerated := by
  simpa using h.eventually_globallyGenerated_mul 1

theorem IsAmple.eventually_isAmple_mul (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, (L^n * M).IsAmple :=
  (h.eventually_exists_unitOpen M).mono fun _ hn => ⟨h.compactSpace,
    fun x => ⟨1, Nat.one_pos, by simpa using hn x⟩⟩

/-! ## Very ample powers -/

section

variable [IsAffine S]

private theorem eventually_embedsChart (f : X ⟶ S) [LocallyOfFiniteType f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {s : X.Raw} (hs : L.Reg s) (ha : IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L^n).EmbedsChart f (s^n) := by
  obtain ⟨B, hb⟩ := f.exists_sectionGenerators ha
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (eventually_all_finset B).mpr (fun b _ => hs.eventually_extend_func (X.regOn_rawOf _ b))]
    with n hn hi
  refine ⟨_, X.unitOpen_pow s hn.ne', ha, B, hb, fun b hmem => ?_⟩
  obtain ⟨w, hw, e, -⟩ := hi b hmem
  exact ⟨w, hw, fun x hx => by rw [e x hx, X.rawOf_apply b hx, Pi.pow_apply]⟩

theorem IsAmple.exists_isVeryAmple (h : L.IsAmple) (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ d : ℕ, 0 < d ∧ (L^d).IsVeryAmple f := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨k, hk, ι, _, s, hg, ha⟩ := h.exists_generates
  obtain ⟨n, hn, hi⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr
    (fun i => eventually_embedsChart f (hg.reg i) (ha i)))).exists
  refine ⟨k*n, Nat.mul_pos hk hn, ?_⟩
  rw [pow_mul]
  refine isVeryAmple_of_embedsChart fun x => ?_
  obtain ⟨i, hx⟩ := hg.exists_isUnit x
  exact ⟨_, (hg.reg i).pow n, hx.pow _, hi i⟩

theorem IsAmple.eventually_isVeryAmple_mul (h : L.IsAmple) (M : X.Line)
    (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∀ᶠ n : ℕ in atTop, (L^n * M).IsVeryAmple f := by
  have := h.compactSpace
  obtain ⟨d, _, hd⟩ := h.exists_isVeryAmple f
  apply eventually_of_add d
  filter_upwards [h.eventually_globallyGenerated_mul M] with n hn
  rw [pow_add, mul_assoc]
  exact hd.mul_globallyGenerated hn

theorem IsAmple.eventually_isVeryAmple (h : L.IsAmple)
    (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∀ᶠ n : ℕ in atTop, (L^n).IsVeryAmple f := by
  simpa using h.eventually_isVeryAmple_mul 1 f

theorem IsAmple.isQuasiProjective (h : L.IsAmple) (f : X ⟶ S) [LocallyOfFiniteType f] :
    IsQuasiProjective f := by
  have := h.compactSpace
  obtain ⟨_, _, hd⟩ := h.exists_isVeryAmple f
  exact hd.isQuasiProjective

theorem IsAmple.isProjective (h : L.IsAmple) (f : X ⟶ S) [IsProper f] :
    IsProjective f :=
  (isProjective_iff f).mpr ⟨h.isQuasiProjective f, inferInstance⟩

end

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

variable {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]

theorem IsQuasiProjective.exists_isAmple [IsQuasiProjective f] :
    ∃ L : X.Line, L.IsAmple := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨L, h⟩ := exists_isVeryAmple f
  exact ⟨L, h.isAmple⟩

theorem IsProjective.exists_isAmple [IsProjective f] :
    ∃ L : X.Line, L.IsAmple :=
  have := isQuasiProjective f
  IsQuasiProjective.exists_isAmple f

theorem isQuasiProjective_iff_exists_isAmple :
    IsQuasiProjective f ↔ LocallyOfFiniteType f ∧ ∃ L : X.Line, L.IsAmple :=
  ⟨fun _ => ⟨IsQuasiProjective.locallyOfFiniteType f, IsQuasiProjective.exists_isAmple f⟩,
    fun ⟨_, _, h⟩ => h.isQuasiProjective f⟩

theorem isProjective_iff_exists_isAmple :
    IsProjective f ↔ IsProper f ∧ ∃ L : X.Line, L.IsAmple :=
  ⟨fun _ => ⟨IsProjective.isProper f, IsProjective.exists_isAmple f⟩,
    fun ⟨_, _, h⟩ => h.isProjective f⟩

end AlgebraicGeometry

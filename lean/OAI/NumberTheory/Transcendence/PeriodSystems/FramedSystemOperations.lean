module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FramedSystems

/-!
# Operations on framed period systems

Valid framed period systems are closed under direct sums, tensor products,
duality, reindexing, and pullback. Principal open restrictions give the common
refinements needed to compare two frames.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Groups Matrix

section Coverage

variable {R : Type*} [CommRing R]

public theorem span_eq_top_of_subset {s t : Set R} (h : Ideal.span s = ⊤) (m : s ⊆ t) :
    Ideal.span t = ⊤ :=
  top_unique (h ▸ Ideal.span_mono m)

public theorem span_eq_top_of_mul {s t u : Set R} (h : Ideal.span s = ⊤) (k : Ideal.span t = ⊤)
    (m : ∀ a ∈ s, ∀ b ∈ t, a * b ∈ u) : Ideal.span u = ⊤ := by
  open scoped Pointwise in
  have c : Ideal.span (s * t) = ⊤ := by
    rw [← Ideal.span_mul_span, h, k, Ideal.mul_top]
  apply span_eq_top_of_subset c
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact m a ha b hb

end Coverage

variable {V W : MarkedBase} {K : IntermediateField ℚ ℂ}

@[expose] public def AffineProbe.awayMap_of_dvd (P : AffineProbe W K) {a b : P.A} (h : a ∣ b) :
    (P.away b).Hom (P.away a) :=
  (P.awayMap b).liftAway (isUnit_of_dvd_unit (map_dvd _ h) (P.away_unit b))

variable {n m i : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq i] [Fintype i]

namespace FramedPeriodSystem.Valid

public theorem ofConst (W : MarkedBase) (X : RSys ⊤ HT n) : (FramedPeriodSystem.ofConst W X).Valid where
  valid := {
    rat := fun _ _ _ σ _ => map_one (GeneralLinearGroup.map σ.toRingHom)
    lc := IsLocallyConstant.const 1
    trans := fun _ _ _ _ _ => one_mul _
    comm := fun _ _ _ z => ((one_mul (X.T z)).trans (mul_one _).symm) }
  read := by
    rintro _ _ _ rfl
    exact ⟨fun _ => rfl, fun _ _ _ => (inv_mul_cancel _).symm⟩
  cover _ := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨_, rfl⟩)
  via := by rintro _ _ _ _ _ _ rfl; rfl
  transition := by
    rintro _ _ _ _ rfl rfl
    refine ⟨1, fun _ => ?_⟩
    rw [map_one, one_mul]

public theorem unit (W : MarkedBase) : (FramedPeriodSystem.unit W).Valid := ofConst ..

public theorem tate (W : MarkedBase) : (FramedPeriodSystem.tate W).Valid := ofConst ..

public theorem zero (W : MarkedBase) : (FramedPeriodSystem.zero W).Valid := ofConst ..

variable {F : FramedPeriodSystem W n} {G : FramedPeriodSystem W m}

private theorem binary (f : F.Valid) (g : G.Valid) {H : FramedPeriodSystem W i}
    (op : ∀ (R : Type) [CommRing R], (GL n R × GL m R) →* GL i R)
    (nat : ∀ {R : Type} [CommRing R] (σ : R →+* ℂ) a b,
      GeneralLinearGroup.map σ (op R (a, b)) =
        op ℂ (GeneralLinearGroup.map σ a, GeneralLinearGroup.map σ b))
    (tor : ∀ t z, H.torus t z = op ℂ (F.torus t z, G.torus t z))
    (sh : ∀ t u h, H.shift t u h = op ℂ (F.shift t u h, G.shift t u h))
    (page : ∀ {K} {P : AffineProbe W K} {Z : P.Frame i},
      H.IsFrame Z ↔ ∃ (X : P.Frame n) (Y : P.Frame m), F.IsFrame X ∧ G.IsFrame Y ∧ Z = fun v =>
        ⟨op ℂ ((X v).P, (Y v).P), fun z => op ℂ ((X v).T z, (Y v).T z)⟩) :
    H.Valid where
  valid := {
    rat := by
      intro t u h σ hσ
      rw [sh]
      exact (nat σ.toRingHom _ _).trans (congrArg (op ℂ) (Prod.ext
        (f.valid.rat t u h σ hσ) (g.valid.rat t u h σ hσ)))
    lc := by
      simp_rw [sh]
      exact (f.valid.lc.prodMk g.valid.lc).comp (op ℂ)
    trans := by
      intro t u v h k
      rw [sh, sh, sh, ← map_mul]
      exact congrArg (op ℂ) (Prod.ext (f.valid.trans _ _ _ h k) (g.valid.trans _ _ _ h k))
    comm := by
      intro t u h z
      rw [sh, tor, tor, ← map_mul, ← map_mul]
      exact congrArg (op ℂ) (Prod.ext (f.valid.comm _ _ h z) (g.valid.comm _ _ h z)) }
  read := by
    intro _ _ _ hz
    obtain ⟨_, _, x, y, rfl⟩ := page.mp hz
    refine ⟨fun v => funext fun z => ?_, fun u v h => ?_⟩
    · dsimp only
      rw [tor, (f.read x).torus, (g.read y).torus]
    · dsimp only
      rw [sh, ← map_inv, ← map_mul]
      exact congrArg (op ℂ) (Prod.ext ((f.read x).shift u v h) ((g.read y).shift u v h))
  cover P := by
    apply span_eq_top_of_mul (f.cover P) (g.cover P)
    rintro a ⟨_, x⟩ b ⟨_, y⟩
    exact ⟨_, page.mpr ⟨_, _, f.via (P.awayMap_of_dvd (dvd_mul_right a b)) x,
      g.via (P.awayMap_of_dvd (dvd_mul_left b a)) y, rfl⟩⟩
  via := by
    intro _ _ _ _ r _ hz
    obtain ⟨_, _, x, y, rfl⟩ := page.mp hz
    exact page.mpr ⟨_, _, f.via r x, g.via r y, rfl⟩
  transition := by
    intro _ _ _ _ h k
    obtain ⟨_, _, x, y, rfl⟩ := page.mp h
    obtain ⟨_, _, x', y', rfl⟩ := page.mp k
    obtain ⟨d, hd⟩ := f.transition x x'
    obtain ⟨e, he⟩ := g.transition y y'
    refine ⟨op _ (d, e), fun v => ?_⟩
    dsimp only
    rw [nat, ← map_mul]
    exact congrArg (op ℂ) (Prod.ext (hd v) (he v))

public theorem sum (f : F.Valid) (g : G.Valid) : (F.sum G).Valid :=
  binary f g (fun _ _ => glSum) (fun σ => map_glSum σ)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Iff.rfl

public theorem tensor (f : F.Valid) (g : G.Valid) : (F.tensor G).Valid :=
  binary f g (fun _ _ => glTens) (fun σ => map_glTens σ)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Iff.rfl

public theorem dual (f : F.Valid) : F.dual.Valid := by
  refine binary f f (fun _ _ => glDual.comp (MonoidHom.fst ..)) (fun σ a _ => map_glDual σ a)
    (fun _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro _ _ _
  constructor
  · rintro ⟨_, x, rfl⟩; exact ⟨_, _, x, x, rfl⟩
  · rintro ⟨_, _, x, _, rfl⟩; exact ⟨_, x, rfl⟩

public theorem reindex (f : F.Valid) (e : n ≃ m) : (F.reindex e).Valid := by
  refine binary f f (fun _ _ => (glReindex e).toMonoidHom.comp (MonoidHom.fst ..))
    (fun σ a _ => map_glReindex σ e a)
    (fun _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro _ _ _
  constructor
  · rintro ⟨_, x, rfl⟩; exact ⟨_, _, x, x, rfl⟩
  · rintro ⟨_, _, x, _, rfl⟩; exact ⟨_, x, rfl⟩

public theorem pull (f : F.Valid) (j : MarkedBaseMap V W) : (F.pull j).Valid where
  valid := {
    rat := fun _ _ e => f.valid.rat _ _ (j.coveringPoint_lift_eq e)
    lc := f.valid.lc.comp_continuous
      (f := fun x : {p : V.Cover × V.Cover // V.coveringPoint p.1 = V.coveringPoint p.2} =>
        (⟨(j.lift x.val.1, j.lift x.val.2), j.coveringPoint_lift_eq x.property⟩ :
          {p : W.Cover × W.Cover // W.coveringPoint p.1 = W.coveringPoint p.2}))
      (((j.continuous.comp continuous_subtype_val.fst).prodMk
        (j.continuous.comp continuous_subtype_val.snd)).subtype_mk _)
    trans := fun _ _ _ h k => f.valid.trans _ _ _ (j.coveringPoint_lift_eq h) (j.coveringPoint_lift_eq k)
    comm := fun _ _ h z => f.valid.comm _ _ (j.coveringPoint_lift_eq h) z }
  read := by
    rintro _ P _ ⟨_, x, rfl⟩
    exact ⟨fun v => (f.read x).torus (P.mapPush j v),
      fun u v h => (f.read x).shift (P.mapPush j u) (P.mapPush j v) h⟩
  cover P := by
    apply span_eq_top_of_subset (f.cover (P.push j))
    rintro a ⟨_, x⟩
    exact ⟨_, _, f.via (P.pushAwayMap j a) x, rfl⟩
  via := by
    rintro _ _ _ _ r _ ⟨_, x, rfl⟩
    exact ⟨_, f.via (r.push j) x, rfl⟩
  transition := by
    rintro _ P _ _ ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    obtain ⟨d, hd⟩ := f.transition x y
    exact ⟨d, fun v => hd (P.mapPush j v)⟩

end FramedPeriodSystem.Valid
end OAI.NumberTheory.Transcendence.PeriodSystems

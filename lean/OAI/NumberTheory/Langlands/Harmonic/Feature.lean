module

public import OAI.NumberTheory.Langlands.Harmonic.StableRing
public import OAI.NumberTheory.Langlands.Hyper.Montage

/-!
# Assembly across all internal grades

Paper 3 L7476: the algebra retraction is available even directly on
hypercohomology with unbounded coefficients.
For bookkeeping the exterior algebra at each level has a per-leg cutoff;
already as coefficient dgas these stabilize through internal grade cutoff.
So we may represent the manuscript definitions just using these stabilized pieces
at each grade, no assumption on behavior of cohomology on direct sums.
Here to also capture the ungraded retract statement, assemble across
internal grades at **cochain** level. Show:

* Coefficients give back exactly those pieces.
* The diagonal is the previous `diagonalAlg`.
* Top filtration still realized by the model.
* Retraction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions Arena Hyper CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K) {Y : Type} [TopologicalSpace Y]
  {P : Permission (TimeGroup K)}
  {C : Type 1} [SmallCategory C]
  (T : Trial ℝ C (H.Labels Y P)) {J : GrothendieckTopology C}

def montage : Montage ℂ C Cutoff where
  A N := H.algebra N T
  gr N := (H.stage N T).internal
  f h := H.dropMap T h
  pres h := (H.through T h).pres
  id N X x :=
    ((H.dropBridge T le_rfl X).congr (Palette.Bridge.id (X := X))
      (fun _ => DFunLike.congr_fun (H.pullB_id P.n N) _) (fun _ => rfl) x).trans
      (Palette.Bridge.id_map x)
  comp h g X x := by
    rw [dropMap_app, dropMap_app, dropMap_app, Palette.Bridge.map_map]
    exact Palette.Bridge.congr _ _ (H.shrink_comp g h P.n) (fun _ => rfl) x

/-- All coefficients together. -/
abbrev feature := (H.montage T).sum

abbrev movie := (H.montage T).internal

/-- Already as coefficient dgas we have exactly the stable pieces. -/
theorem feature_through (N : Cutoff) :
    (H.movie T).Through (H.stage N T).internal.toInternal N.val ((H.montage T).eval N).cycle :=
  (H.montage T).through N N.val fun _ h => H.through T h

lemma movie_upper : (H.movie T).Upper := by
  intro X i n x hx hz e
  exact Subtype.ext (funext fun N => (H.stage N T).upper
    (((H.montage T).eval_pres N X).pres hx) ((((H.montage T).eval N).app X).homog hz) e)

abbrev movieTop (J) (i) :=
  ((H.movie_upper T).top J i).map RingH.ofH.toLinearMap

abbrev scr (J) : ((H.movie T).signed J).Hom (H.diagonalGrade T J) :=
  (H.montage T).diagMap J

private lemma enoughN (n : ℤ) : ∃ N : Cutoff, n ≤ N.val :=
  ⟨⟨n.toNat + 2, by omega⟩, show n ≤ (n.toNat+2 : ℕ) by omega⟩

/-- The diagonal is exactly the stable diagonal. -/
theorem scr_bijective : Function.Bijective (H.scr T J) :=
  (H.montage T).bijective J (fun n =>
    let ⟨N, h⟩ := enoughN n
    ⟨N, _, h, fun _ g => H.through T g⟩)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open CompactlySupported

variable {d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ} {d : C_c(Y, ℂ) →ₗ[ℂ] ℂ}
  {H T} (p : H.Prepared d₀ d J T)

private theorem invert {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {a : Signed ℂ A} {b : Signed ℂ B} {f : a.Hom b} (h : Function.Bijective f) :
    ∃ g : b.Hom a, ∀ x, f (g x) = x := by
  let g := AlgEquiv.ofBijective f.toAlgHom h
  have e x : f (g.symm x) = x := g.apply_symm_apply x
  refine ⟨⟨g.symm.toAlgHom, Grade.degree_zero_iff.mpr fun t x => h.1 ?_⟩, e⟩
  change f (a.scale t (g.symm x)) = f (g.symm _)
  rw [← f.scale, e, e]

/-- Top realization (membership + read model representatives exactly as
before) with all coefficients at once, and retraction. -/
theorem Recital.feature (r : Recital p) :
    ∃ (f : (H.R P.n).signed.Hom (RingH.signed J (H.feature T)))
      (g : (RingH.signed J (H.feature T)).Hom (H.R P.n).signed),
      Function.LeftInverse g f ∧
      (∀ N x, RingH.post ((H.montage T).eval N) (f x) = p.play N x) ∧
      ∀ i y, y ∈ H.movieTop T J i ↔ ∃ x, (H.R P.n).gr.Homog i x ∧ f x = y := by
  obtain ⟨a, ha⟩ := invert (H.scr_bijective (J := J) T)
  let f := ((H.movie T).incl J).comp (a.comp p.playD)
  have he N x : RingH.post ((H.montage T).eval N) (f x) = p.play N x :=
    congrArg (H.level T J N) (ha (p.playD x))
  obtain ⟨M, -⟩ := enoughN 0
  obtain ⟨g, hg⟩ := r.retraction M
  refine ⟨f, g.comp (RingH.post ((H.montage T).eval M)), ?_, he, ?_⟩
  · intro x
    exact (congrArg g (he M x)).trans (hg x)
  intro i y
  obtain ⟨N, hN⟩ := enoughN i
  have t := H.feature_through T N
  have hf (x) (hx : (H.R P.n).gr.Homog i x) :
      f x ∈ (H.movie T).diagonal J ∧ (RingH.signed _ _).Homog i (f x) :=
    ⟨(a (p.playD x)).prop, f.homog hx⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := ((r.realizes N).top i
      (RingH.post ((H.montage T).eval N) (RingH.ofH y))).mp
      ⟨_, (H.movie_upper T).post_top _ t.pres hy, rfl⟩
    exact ⟨x, hx, (RingH.stable _ t hN).injOn (hf _ hx)
      ((H.movie_upper T).top_diag hy) ((he N x).trans e)⟩
  · rintro ⟨x, hx, rfl⟩
    let y := RingH.ofH.symm (f x)
    obtain ⟨w, hw, e⟩ := ((r.realizes N).top i
      (RingH.post ((H.montage T).eval N) (f x))).mpr ⟨x, hx, (he N x).symm⟩
    obtain rfl : w = Hyper.H.post ((H.montage T).eval N).cycle y :=
      RingH.ofH.injective e
    have hy := (H.stage N T).upper.post_top (H.movie_upper T) t.pres_back hw
    refine ⟨_, hy, ?_⟩
    exact t.left hN (x := y) (((H.movie T).toInternal.diag_iff (hf _ hx).2).mp (hf _ hx).1)

end OAI.NumberTheory.Langlands.Harmonic

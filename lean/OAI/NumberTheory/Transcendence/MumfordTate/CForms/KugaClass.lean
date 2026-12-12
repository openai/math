module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaReading
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaRestriction
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Kuga–Sato classes and their readings

This layer propagates from rational sheets to classes for all the
newforms of interest in one Kuga–Sato space together with one box
giving coefficient readings. We descend the series by Galois
invariance and then carry through both the cohomological extraction
property and the action under coefficient transport.

The extraction and reading interfaces separate a computation on
forms (`TestData` and criterion `exists_testData`) from properties
of general cohomological comparisons (`Reader` et al).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Groups

variable {K : Type} [Field K] [Algebra K ℂ] {I : Type}

lemma DefinedOver.le_of_rat_finite_dim {W U : Submodule ℂ (I → ℂ)}
    [FiniteDimensional ℂ W] (h : DefinedOver K (SetLike.coe W))
    (hr : ∀ v ∈ W, IsRationalPoint K v → v ∈ U) :
    W ≤ U := by
  classical
  let P (i : I) := LinearMap.ker (LinearMap.proj i ∘ₗ W.subtype)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := wellFounded_lt.has_min
    (Set.range fun s : Finset I => s.inf P) (Set.range_nonempty _)
  let l : (I → ℂ) →ₗ[ℂ] (s → ℂ) := LinearMap.pi (fun i => LinearMap.proj i.val)
  have inj : (SetLike.coe W).InjOn l := by
    intro x hx y hy e
    let d : W := ⟨x - y, W.sub_mem hx hy⟩
    have hd : d ∈ s.inf P := Submodule.mem_finsetInf.mpr fun j hj =>
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun e ⟨j, hj⟩))
    funext i
    have hi : s.inf P ≤ P i := by
      have a := hs _ (Set.mem_range_self (insert i s))
      rw [Finset.inf_insert] at a
      exact inf_eq_right.mp (eq_of_le_of_not_lt inf_le_right a)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hi hd))
  have hw : DefinedOver K (SetLike.coe (W.map l)) :=
    h.image (fun _ _ _ => rfl) (f := l)
  have : W.map l ≤ (W ⊓ U).map l := by
    apply hw.le_of_rat
    rintro _ ⟨x, hx, rfl⟩ e
    exact ⟨x, ⟨hx, hr x hx (fun σ g => inj (h σ g hx) hx (e σ g))⟩, rfl⟩
  intro x hx
  obtain ⟨y, ⟨hy,hyu⟩, e⟩ := this (Submodule.mem_map_of_mem (f := l) hx)
  rwa [← inj hy hx e]

end Groups

namespace MumfordTate.CForms.Kuga

open Detector Groups MixedTate.Elliptic MixedTate.Modular.Weight
open Matrix

variable {n M : ℕ}

/-- Coefficient sequence at cusp width one. -/
def coeff : SF n M →ₗ[ℂ] (ℕ → ℂ) :=
  LinearMap.pi (coeffLinear n M)

lemma coeff_injective : Function.Injective (coeff (n := n) (M := M)) :=
  fun _ _ h => coeff_ext (fun i _ => congrFun h i)

lemma coeff_atLevel (f : Newform n) (hf : f.level ∣ M) :
    coeff (atLevel f hf) = f.a := by
  funext i
  change MixedTate.Modular.coeff (atLevel f hf) i = _
  rw [Space.coe_atLevel]

def ratSeries (n M : ℕ) : Set (ℕ → ℂ) :=
  {a | a ∈ (coeff (n := n) (M := M)).range ∧ IsRationalPoint ℚ a}

lemma series_mem_span [Theory] (f : Newform n) (hf : f.level ∣ M) :
    f.a ∈ Submodule.span ℂ (ratSeries n M) := by
  let s := Newform.a '' {g : Newform n | g.level = f.level}
  have hd : DefinedOver ℚ s := by
    rintro σ _ _ ⟨g,hg,rfl⟩
    exact ⟨g.gal (galCEqv σ), (Theory.gal_level _ _).trans hg, funext (Theory.gal_a _ _)⟩
  have := FiniteDimensional.span_of_finite ℂ (A := s) ((Theory.finite _ _).image _)
  have hr : Submodule.span ℂ s ≤ (coeff (n := n) (M := M)).range := by
    rw [Submodule.span_le]
    rintro _ ⟨g,hg,rfl⟩
    have : g.level ∣ M := (show g.level = _ from hg).symm ▸ hf
    exact ⟨_, coeff_atLevel g this⟩
  have h : Submodule.span ℂ s ≤ Submodule.span ℂ (ratSeries n M) :=
    hd.sub_span.le_of_rat_finite_dim (fun _ hx hxp => Submodule.subset_span ⟨hr hx, hxp⟩)
  exact h (Submodule.subset_span ⟨f, rfl, rfl⟩)

namespace Space

variable {T : KSModel M} (S : Space T n)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι) (R : Rule)

abbrev Extractor := Sheet S.X (middle n) → S.Forms

/-- A test box with point whose readings give coefficients. -/
structure TestData (e : S.Extractor) where
  B : Box n
  x : S.X.X.pt (B.R (Vertex.full n))
  faces : B.Faces x
  read (f : SF n M) : IsRationalPoint ℚ (coeff f) →
    ∃ s : Sheet S.X (middle n), S.Represents f (e s) ∧
      ∀ m, (B.reading S.X x s.val m : ℂ) = (M : ℂ)^n * coeff f m

/-- Extraction on the last step of the filtration
(arbitrarily extended linearly). -/
structure Reader (e : S.Extractor) where
  Q : (ι → ℂ) →ₗ[ℂ] S.Forms
  integrate (v) : S.Tall r R v →
    readSmooth S.X (middle n) (r.B v) = (Q v).integralClass (middle n)
  sheet (s : Sheet S.X (middle n)) (v) :
    (∀ i, (r.period.val *ᵥ v) i = (r.d.repr (sheetClass S.X _ s) i : ℂ)) →
    S.Tall r R v ∧ Q v = e s

variable {S} {e : S.Extractor}

/-- Detection pair condition. -/
def TestData.Accepts (d : S.TestData e) (v : ι → ℂ) (a : ℕ → ℂ) : Prop :=
  (r.period.val *ᵥ v, (M : ℂ)^n • a) ∈ d.B.pairs S.X d.x r.d

variable {r R}

structure Found (q : S.Reader r R e) (d : S.TestData e)
    (v : ι → ℂ) (a : ℕ → ℂ) : Prop where
  tall : S.Tall r R v
  represents : ∃ f : SF n M, coeff f = a ∧ S.Represents f (q.Q v)
  accepts : d.Accepts r v a

namespace Found

variable (q : S.Reader r R e) (d : S.TestData e)

lemma zero : Found q d 0 0 where
  tall _ := by simp
  represents := ⟨0, map_zero _, by rw [map_zero]; exact .zero _⟩
  accepts := by
    rw [TestData.Accepts, mulVec_zero, smul_zero]
    exact (d.B.pairs ..).zero_mem

variable {q d} {v w : ι → ℂ} {a b : ℕ → ℂ}

lemma add (h : Found q d v a) (g : Found q d w b) : Found q d (v+w) (a+b) where
  tall t := by rw [mulVec_add, h.tall t, g.tall t, smul_add]
  represents := by
    obtain ⟨f,rfl,hf⟩ := h.represents
    obtain ⟨l,rfl,hl⟩ := g.represents
    rw [map_add]
    exact ⟨f+l, map_add .., hf.add hl⟩
  accepts := by
    rw [TestData.Accepts, mulVec_add, smul_add]
    exact (d.B.pairs ..).add_mem h.accepts g.accepts

lemma smul (h : Found q d v a) (c : ℂ) : Found q d (c • v) (c • a) where
  tall t := by rw [mulVec_smul, h.tall t, smul_comm]
  represents := by
    obtain ⟨f,rfl,hf⟩ := h.represents
    rw [map_smul]
    exact ⟨c • f, map_smul .., hf.smul c⟩
  accepts := by
    rw [TestData.Accepts, mulVec_smul, smul_comm _ c]
    exact (d.B.pairs ..).smul_mem c h.accepts

variable {f : Newform n}

lemma rep (h : Found q d v f.a) (hf : f.level ∣ M) :
    S.Represents f (q.Q v) := by
  obtain ⟨_, e, h⟩ := h.represents
  rw [coeff_injective (e.trans (coeff_atLevel f hf).symm), coe_atLevel] at h
  exact h

lemma isClass (h : Found q d v f.a) (hf : f.level ∣ M) :
    S.IsClass r f v :=
  ⟨_, h.rep hf, q.integrate _ h.tall⟩

lemma ne_zero (h : Found q d v f.a) (hf : f.level ∣ M) : v ≠ 0 :=
  fun e => (h.rep hf).ne f.ne_zero (by rw [e, map_zero])

variable (q d)

/-- Simultaneous condition for all automorphisms. -/
def All (v : ι → ℂ) (a : ℕ → ℂ) : Prop :=
  Found q d v a ∧ ∀ σ, Found q d (((R.obj r).jump σ).val *ᵥ twist σ v) (twist σ a)

lemma rat (ha : a ∈ ratSeries n M) : ∃ v, All q d v a := by
  obtain ⟨⟨f,rfl⟩, hf⟩ := ha
  obtain ⟨s, hs, he⟩ := d.read f hf
  let u : ι → ℂ := fun i => r.d.repr (sheetClass S.X _ s) i
  let v := (r.period⁻¹).val *ᵥ u
  have ep : r.period.val *ᵥ v = u := by
    unfold v
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h : Found q d v (coeff f) := by
    obtain ⟨ht, eq⟩ := q.sheet s v (congrFun ep)
    refine ⟨ht, ⟨f, rfl, by rwa [eq]⟩, ?_⟩
    rw [TestData.Accepts, ep]
    have h := d.B.pair_mem S.X d.x r.d s
    rw [Detector.Box.pair_apply, funext he] at h
    exact h
  refine ⟨v, h, fun σ => ?_⟩
  have eu : twist σ u = u := by
    funext i
    rw [twist_pi_apply, twist_complex]
    exact map_ratCast _ _
  rw [hf σ (.rat _), RSys.jump, R.obj_P, Units.val_mul, ← mulVec_mulVec,
    show (twist σ r.period).val = twist σ r.period.val from rfl,
    ← twist_matrix_mulVec, ep, eu]
  exact h

lemma exists_all [Theory] (hf : f.level ∣ M) : ∃ v, All q d v f.a := by
  have ha := series_mem_span f hf
  generalize f.a = a at *
  induction ha using Submodule.span_induction with
  | mem a ha => exact rat q d ha
  | zero =>
    refine ⟨0, zero _ _, fun σ => ?_⟩
    rw [twist_zero, twist_zero, mulVec_zero]
    exact zero _ _
  | add a b _ _ h g =>
    obtain ⟨v, h, ht⟩ := h
    obtain ⟨w, g, gt⟩ := g
    refine ⟨v+w, h.add g, fun σ => ?_⟩
    rw [twist_add, twist_add, mulVec_add]
    exact (ht σ).add (gt σ)
  | smul c a _ h =>
    obtain ⟨v, h, ht⟩ := h
    refine ⟨c • v, h.smul c, fun σ => ?_⟩
    rw [twist_smul, twist_smul, mulVec_smul]
    exact (ht σ).smul _

end Found

theorem packet [Theory] [Cell.HBFinite]
    (hr : S.Reality r R) (hs : S.Split r R)
    (d : S.TestData e) (q : S.Reader r R e) (HE : EichlerInput) :
    ∃ A : Packet (R.obj r) n M, ∀ f : Newform n, f.level ∣ M →
      S.IsClass r f (A.hol f) ∧ d.Accepts r (A.hol f) f.a := by
  choose! v hv using fun (f : Newform n) (hf : f.level ∣ M) => Found.exists_all q d hf
  have cl (f) (hf) := (hv f hf).1.isClass hf
  have hc : S.Collection r R v := {
    tall := fun f hf => (hv f hf).1.tall
    represents := cl
    ne_zero := fun f hf => (hv f hf).1.ne_zero hf
    jump := by
      intro f hf σ
      have hg : (f.gal (galCEqv σ)).level ∣ M := by rwa [Theory.gal_level]
      apply IsClass.unique _ (cl _ hg)
      refine Found.isClass (q := q) (d := d) ?_ hg
      rw [funext (Theory.gal_a (galCEqv σ) f)]
      exact (hv f hf).2 σ
  }
  obtain ⟨A, rfl⟩ := packet_of_split hr hc hs HE
  exact ⟨A, fun f hf => ⟨cl f hf, (hv f hf).1.accepts⟩⟩

/-! ## Producing test data -/

open AlgebraicGeometry CategoryTheory Geo
open Analytic Analytic.Form KCover

abbrev anRes (S : Space T n) (j : T.kuga n ⟶ S.X) :=
  pullGlobal (j.pt (s := Qc)) (j.hom.regAt_an j.over)

lemma Represents.scale {f : SF n M} {α} (ha : S.Represents f α) :
    S.anRes (T.kScale (fun _ => M) ≫ S.j) α = (M ^ n) • S.res α := by
  apply T.unifPull_injective
  trans rescalePull (fun _ => M) (T.unifPull (S.res α))
  · simp only [Model.unifPull, anRes, rescalePull, Space.res, pullGlobal]
    erw [← pull_comp, ← pull_comp, ← pull_comp]
    apply pull_congr
    intro w _
    simp [SFT.pt_comp, rescale]
  rw [ha.res, map_smul, map_smul, pull_peak, topCover_rescale, map_nsmul, map_smul, pull_peak]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_natCast]
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, smul_comm]

/-- Given a faithful forms comparison on the open and
the analytic formula, propagate to test box readings. -/
lemma exists_testData (h : Detector.Tate.HasAnnulusTests)
    (g : (gforms (T.kuga n)).E (middle n) →+ Analytic.Form ((T.kuga n).pt Qc))
    (inj : Function.Injective g)
    (nat : ∀ (j : T.kuga n ⟶ S.X) (s : Sheet S.X (middle n)),
      g (((NΓ ℚ).map j.op).f (middle n) s.val) = S.anRes j (e s))
    (rep : ∀ (A : Cubic.Input T n) (s : Sheet S.X (middle n)),
      Cubic.IsKS (fam S.X) A S.j.hom s.val → S.Represents A.f (e s)) :
    Nonempty (S.TestData e) := by
  obtain ⟨B, ⟨d⟩⟩ := h T n
  refine ⟨⟨B, d.pt S.j, d.pt_faces S.j, fun f hr => ?_⟩⟩
  obtain ⟨A, rfl⟩ := Cubic.exists_input T f (fun i => by
    obtain ⟨u,hu⟩ := isRationalPoint_iff.mp ((isRationalPoint_pi_iff.mp hr) i)
    rw [eq_ratCast] at hu
    exact ⟨u,hu⟩)
  obtain ⟨s,hs⟩ := Cubic.exists_sheet S.j A
  have ha := rep A s hs
  refine ⟨s,ha,d.reading hs ?_⟩
  apply inj
  erw [map_nsmul g, nat _ s, nat _ s]
  exact ha.scale

end Space
end MumfordTate.CForms.Kuga
end OAI.NumberTheory.Transcendence

module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyCalmAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CoinSky
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Liquid
import OAI.NumberTheory.Langlands.Price.IsIntegral.HeartLength
import OAI.NumberTheory.Langlands.DG.Control
import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Proof of the probe scanner law

Apply a translated sky arbitrarily high.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Limits DG Probe Flight Filter ArithmeticShtukas.Bear.CoinSky

section
attribute [local irreducible] DGCat.instCategoryObj DGCat.Obj.h DGCat.Obj.comp DMap.h Strict.h

private lemma scale {C : TriCat.{0}} {P : Price C} (c : P.DirectComplete) {r : ℝ} (p : 0 < r) :
    (P.scale r 0).DirectComplete := by
  have f : (P.scale r 0).MapBounded P (𝟭 C) := by
    simpa only [Price.scale_inv _ p] using (P.scale r 0).mapBounded_scale (inv_pos.mpr p) (-0)
  intro X w s
  obtain ⟨Y,g,h,t⟩ := c (s.map C.exact_id f)
  exact ⟨Y,g,h,(P.mapBounded_scale p 0).tendsto_cost C.exact_id t⟩

variable {ι : Type}

/- Choose origin for arbitrary eventual test. -/
private lemma high {P : (ι → ℚ) → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∃ u : Zoom ι, ∃ a, Sky.Left a ∧ a ≤ 0 ∧ ∀ x, a ≤ x → P (u.level x) := by
  obtain ⟨x,t⟩ := eventually_atTop.mp h
  let u : Zoom ι := ⟨1, fun i => 1 + x i, fun _ => one_pos⟩
  refine ⟨u, fun _ => -1, fun _ => neg_one_lt_zero, fun _ => neg_one_lt_zero.le, fun y hy => t _ ?_⟩
  intro i
  have e : -1 ≤ y i := hy i
  change x i ≤ 1 * y i + (1 + x i)
  linarith

variable {D : DGCat.{0}} [Stable D] {d : ι → ℕ} {L : Metal}
  (j : D ⟶ cat ℚ d L.C)

private abbrev see (x : ι → ℚ) : D.triCat ⥤ L.C.triCat := j.h ⋙ eval ℚ d L.C x

private lemma see_exact (x) : TriCat.Exact (see j x) := j.exact.comp (eval_exact ..)

private abbrev look (u : Zoom ι) : Sky ι D.triCat L.heart :=
  sky (M := L) (fun x => see_exact j (u.level x))

private lemma lit {u : Zoom ι} {a} {X} (h : ∀ x, a ≤ x →
    L.price.Icc 0 0 ((see j (u.level x)).obj X)) :
    (look j u).Lit a X :=
  lit_of_in _ fun x hx => (onHeart (h x hx)).2

private lemma lamp (u : Zoom ι) :
    TriCat.Exact (j.h ⋙ (u.res d L.C).h : D.triCat ⥤ (cat ℚ d L.C).triCat) :=
  j.exact.comp (u.res d L.C).exact

private lemma sample (u : Zoom ι) (x) :
    Nonempty (AI ((look j u).test x) ((Sky.ofProbe (lamp j u) (H L)).test x)) := by
  let i : see j (u.level x) ≅ ((j.h ⋙ (u.res d L.C).h) ⋙ eval ℚ d L.C x) :=
    Functor.isoWhiskerLeft _ (eqToIso (u.eval_res d L.C x)).symm
  let t := Functor.isoWhiskerRight i (testHeart L)
  exact ⟨{ app := fun X => asA (t.app (D.triCat.unpack X))
           natural := fun f => t.hom.naturality f.untri }⟩

variable [PricingAPI] [ComparisonAPI] [Fintype ι]
  (m : L.Good)
  (h : ∀ z ∈ upper, ∃ P r, Price.DirectComplete P ∧
    j.Shows P (Probe.price d ⟨_,m.complete⟩ z) r)
include h

private lemma vouch (u : Zoom ι) (τ : ℚ) (p : 0 < τ) :
    ∃ P Q : Price D.triCat, P.DirectComplete ∧ Q.DirectComplete ∧ P.Display Q (𝟭 _) ∧
      Q.Display (price d ⟨_,m.complete⟩ (fun _ => -1 + τ * Complex.I)) (j.h ⋙ (u.res d L.C).h) := by
  have a : (fun _ : ι => -1 + τ * Complex.I) ∈ upper := by intro; simp [p]
  have b := u.symm.param_mem a
  obtain ⟨P,r,c,s⟩ := h _ b
  refine ⟨_,_,scale c s.pos,scale c s.pos,.refl _,?_⟩
  have k := s.display.trans (u.display _ d b)
  rwa [Zoom.param_symm] at k

private lemma way [SkyAPI] (u : Zoom ι) :
    letI := m.integral.iMeasured
    (look j u).Path (𝟭 _) :=
  letI := m.integral.iMeasured
  SkyAPI.path m.complete m.integral.iMeasured_zeroth (lamp j u)
    (sample j u) (vouch j m h u)

private abbrev Hot (X) := ∀ᶠ x in atTop, L.price.Icc 0 0 ((see j x).obj X)

private lemma calm [SkyCalmAPI] {X Y} (x : Hot j X) (y : Hot j Y) : D.NoNeg X Y := by
  let := m.integral.iMeasured
  obtain ⟨u,a,-,l,b⟩ := high (x.and y)
  have c := SkyCalmAPI.calm m.complete m.integral.iMeasured_zeroth (lamp j u)
    (sample j u) (vouch j m h u)
    (lit j fun t ht => (b t (l.trans ht)).1)
    (lit j fun t ht => (b t (l.trans ht)).2)
  exact D.noNeg_shift.mpr (fun n hn => ⟨fun f g => (c n hn f).trans (c n hn g).symm⟩)

variable [SkyAPI]

private lemma faithful {X Y} (x : Hot j X) (y : Hot j Y)
    (f g : X ⟶ Y) (e : ∀ᶠ t in atTop, (see j t).map f = (see j t).map g) :
    f = g := by
  let := m.integral.iMeasured
  obtain ⟨u,a,k,l,b⟩ := high (x.and (y.and e))
  exact (way j m h u).faithfulTop
    ⟨a,k,lit j fun t ht => (b t ht).1⟩
    (lit j fun t ht => (b t (l.trans ht)).2.1)
    f g (congrArg (testHeart L).map (b 0 l).2.2)

private lemma iso {X Y : D.Obj} (f : X ⟶ Y)
    (i : ∀ᶠ t in atTop, IsIso ((see j t).map f)) : IsIso f := by
  obtain ⟨Z,g,q⟩ := D.triCat.cone f
  have z := i.mono fun t ht => (see_exact j t q).iso₁_iff.mp ht
  have w : Hot j Z := z.mono fun _ a => ⟨fun _ _ => L.price.high_zero _ a, L.price.low_zero _ a⟩
  exact q.iso₁ ((IsZero.iff_id_eq_zero _).mpr
    (faithful j m h w w _ _ (z.mono fun _ a => a.eq_of_src _ _)))

private lemma good [SkyCalmAPI] [OracleLaw] : (Scanner.scan L j).Good where
  metal := m
  iso := iso j m h
  noNeg := calm j m h
  faithful := faithful j m h
  extend := by
    intro M _ Ω r q f hr hq p
    change ∀ᶠ t in atTop, Rich Ω L (r.map (see j t)) at hr
    change Hot j q.tgt at hq
    obtain ⟨u,a,k,l,b⟩ := high (hr.and (hq.and p))
    let := m.integral.iMeasured
    let := m.integral.iMeasured_complete m.complete
    apply (OracleLaw.power (way j m h u) Ω).extend
    · exact ⟨a,k,⟨lit j fun t ht => (b t ht).1.pure.1,lit j fun t ht => (b t ht).1.pure.2⟩,
        fun t ht => (b t ht).1.assembled m⟩
    · exact lit j fun t ht => (b t (l.trans ht)).2.1
    · intro t ht
      obtain ⟨g,e⟩ := (b t (l.trans ht)).2.2
      exact ⟨Row.mapHom g (testHeart L),congrArg (testHeart L).map e⟩

end

public theorem scannerLaw [SkyAPI] [SkyCalmAPI] [OracleLaw] [ComparisonAPI] :
    ScannerLaw where
  good m h := good _ m h

end OAI.NumberTheory.Langlands.LatticeModifications.Cache

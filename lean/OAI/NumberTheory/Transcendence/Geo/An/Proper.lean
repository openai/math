module

public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial

/-!
# Universal closedness implies analytic properness

Extending absolute complex point functoriality to properness, with **no**
finite type or separation assumptions.

We use an ultrafilter test. First get a limit on underlying scheme points,
after enlarging by auxiliary affine coordinates realizing every family of
complex numbers converging along our ultrafilter. This gives control of
evaluation on the stalk of the candidate limit: a product cannot be
eventually 1 if one factor is a nonunit there. Consequently every regular
function has converging evaluations and every nonunit evaluates to 0 in the
limit.
-/

noncomputable section

open Filter Topology CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {I : Type} {l : Ultrafilter I}

namespace pt

private theorem cocompact_of_not_convergent {v : I → ℂ} (h : ¬∃ b, Tendsto v l (𝓝 b)) :
    Tendsto v l (cocompact ℂ) := by
  change (l.map v : Filter ℂ) ≤ _
  refine hasBasis_cocompact.ge_iff.mpr fun K hK => Ultrafilter.compl_mem_iff_notMem.mpr fun he => ?_
  obtain ⟨b,_,hb⟩ := hK.ultrafilter_le_nhds (l.map v) (le_principal_iff.mpr he)
  exact h ⟨b,hb⟩

private theorem limit_eval {u : I → X.pt ℂ} {a : X}
    (ha : Tendsto (fun i => (u i).support) l (𝓝 a))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, X.RegAt a t ∧ (∀ i, (u i).eval t = v i) ∧ (IsUnit (t a) → b ≠ 0))
    (s : X.Raw) (hs : X.RegAt a s) :
    ∃ c, Tendsto (fun i => (u i).eval s) l (𝓝 c) ∧ (c ≠ 0 → IsUnit (s a)) := by
  let v := fun i => (u i).eval s
  have main {b} (hb : Tendsto (fun i => (v i)⁻¹) l (𝓝 b)) (hn : ∀ᶠ i in l, v i ≠ 0) :
      IsUnit (s a) ∧ b ≠ 0 := by
    obtain ⟨t,ht,he,hu⟩ := test hb
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s a * t a) with h|h
    · exact ⟨isUnit_of_mul_isUnit_left h, hu (isUnit_of_mul_isUnit_right h)⟩
    · have hr : X.RegAt a (1 - s*t) := (X.regAt_one _).sub (hs.mul ht)
      obtain ⟨i,hi,hv⟩ := ((ha.eventually (hr.eventually_isUnit h)).and hn).exists
      have hu : IsUnit ((u i).eval (1 - s*t)) := hi.map (u i).evalOs
      exact (hu.ne_zero (by
        rw [map_sub,map_one,map_mul,he]
        exact sub_eq_zero.mpr (mul_inv_cancel₀ hv).symm)).elim
  obtain ⟨c,hc⟩ : ∃ c, Tendsto v l (𝓝 c) := by
    by_contra h
    have hv := cocompact_of_not_convergent h
    have hn : ∀ᶠ i in l, v i ≠ 0 := hv (hasBasis_cocompact.mem_of_mem (isCompact_singleton (x := 0)))
    rw [← Metric.cobounded_eq_cocompact] at hv
    exact (main (tendsto_inv₀_cobounded.comp hv) hn).2 rfl
  exact ⟨c,hc,fun h => (main (hc.inv₀ h) (hc.eventually (eventually_ne_nhds h))).1⟩

private theorem exists_of_support {u : I → X.pt ℂ} {a : X}
    (ha : Tendsto (fun i => (u i).support) l (𝓝 a))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, X.RegAt a t ∧ (∀ i, (u i).eval t = v i) ∧ (IsUnit (t a) → b ≠ 0)) :
    ∃ x, Tendsto u l (𝓝 x) ∧ x.support = a := by
  have aux (r : X.Os a) : ∃ b : ℂ, (b ≠ 0 → IsUnit r) ∧
      ∀ {s : X.Raw}, X.RegAt a s → s a = r →
        Tendsto (fun i => (u i).eval s) l (𝓝 b) := by
    obtain ⟨t,ht,rfl⟩ := X.exists_regAt r
    obtain ⟨b,hb,hn⟩ := limit_eval ha test t ht
    exact ⟨b,hn,fun {s} hs e => hb.congr'
      ((ha.eventually (ht.eventuallyEq hs e.symm)).mono fun _ h => eval_congr _ h)⟩
  choose v hn hv using aux
  let g : X.Os a →+* ℂ := {
    toFun := v
    map_zero' := tendsto_nhds_unique (hv _ (X.regAt_zero a) rfl)
      (by simp only [map_zero]; exact tendsto_const_nhds)
    map_one' := tendsto_nhds_unique (hv _ (X.regAt_one a) rfl)
      (by simp only [map_one]; exact tendsto_const_nhds)
    map_add' := by
      intro x y
      obtain ⟨s,hs,rfl⟩ := X.exists_regAt x
      obtain ⟨t,ht,rfl⟩ := X.exists_regAt y
      exact tendsto_nhds_unique (hv _ (hs.add ht) rfl)
        (by simp only [map_add]; exact (hv _ hs rfl).add (hv _ ht rfl))
    map_mul' := by
      intro x y
      obtain ⟨s,hs,rfl⟩ := X.exists_regAt x
      obtain ⟨t,ht,rfl⟩ := X.exists_regAt y
      exact tendsto_nhds_unique (hv _ (hs.mul ht) rfl)
        (by simp only [map_mul]; exact (hv _ hs rfl).mul (hv _ ht rfl))
  }
  have : IsLocalHom g := ⟨fun _ h => hn _ h.ne_zero⟩
  refine ⟨(X.ptOs a).map g, ?_, by rw [support_map, support_ptOs]⟩
  rw [tendsto_iff, support_map, support_ptOs]
  exact ⟨ha, fun s hs => by rw [eval_map, eval_ptOs]; exact hv _ hs rfl⟩

end pt

namespace Hom

private theorem proper_aux (f : X ⟶ Y) [UniversallyClosed f] {u : I → X.pt ℂ} {y : Y.pt ℂ}
    (h : Tendsto (fun i => f.pt (u i)) l (𝓝 y))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, Y.RegAt y.support t ∧ (∀ i, (f.pt (u i)).eval t = v i)) :
    ∃ x, f.pt x = y ∧ Tendsto u l (𝓝 x) := by
  have hy := (pt.tendsto_iff.mp h).1
  obtain ⟨a,e,ha⟩ := (isProperMap_iff_ultrafilter.mp f.isProperMap).2
    (𝒰 := l.map (fun i => (u i).support)) (y := y.support) (by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]; exact hy)
  obtain ⟨x,hx,he⟩ := pt.exists_of_support (u := u) ha (by
    intro v b hb
    obtain ⟨t,ht,het⟩ := test hb
    refine ⟨f.rawMap t, RegAt.map f a (by rwa [e]), fun i => by rw [← pt.eval_pt,het], fun hu => ?_⟩
    have htlim := (pt.tendsto_iff.mp h).2 t ht
    simp only [het] at htlim
    rw [tendsto_nhds_unique hb htlim]
    refine IsUnit.ne_zero (IsUnit.map y.evalOs ?_)
    rw [← e]
    rwa [rawMap_apply, isUnit_map_iff] at hu)
  have es : (f.pt x).support = y.support := by rw [pt.support_pt, he, e]
  refine ⟨x, pt.eq_of_eval_reg _ _ es (fun t ht => ?_),hx⟩
  exact tendsto_nhds_unique ((pt.tendsto_iff.mp ((f.continuous_pt.tendsto x).comp hx)).2 t ht)
    ((pt.tendsto_iff.mp h).2 t (es ▸ ht))

open OAI.NumberTheory.Transcendence.Analytic in
private theorem hasTest (I : Type) (l : Ultrafilter I) :
    ∃ (Z : Scheme.{0}) (v : I → Z.pt ℂ) (z : Z.pt ℂ),
      Tendsto v l (𝓝 z) ∧ ∀ {w : I → ℂ} {b}, Tendsto w l (𝓝 b) →
        ∃ t, Z.RegAt z.support t ∧ ∀ i, (v i).eval t = w i := by
  let J := {p : (I → ℂ) × ℂ // Tendsto p.1 l (𝓝 p.2)}
  let e := fun x : J → ℂ => Sp.pt (MvPolynomial.eval x)
  have he : Continuous e := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_id (k := .hol)).pt_mvEval.continuousAt
  refine ⟨_, fun i => e (fun j => j.1.1 i), e (fun j => j.1.2),
    (he.tendsto _).comp (tendsto_pi_nhds.mpr fun j => j.2), ?_⟩
  intro w b h
  exact ⟨Sp.raw (MvPolynomial.X ⟨(w,b),h⟩), Sp.regAt_raw .., fun _ => by simp [e]⟩

private theorem proper_lift (f : X ⟶ Y) [UniversallyClosed f]
    {u : I → X.pt ℂ} {y : Y.pt ℂ} (h : Tendsto (f.pt ∘ u) l (𝓝 y)) :
    ∃ x, f.pt x = y ∧ Tendsto u l (𝓝 x) := by
  obtain ⟨Z,v,z,hz,test⟩ := hasTest I l
  let g : Y ⨯ Z ⟶ Y := prod.fst
  let w := fun i => pt.prodPair (f.pt (u i)) (v i)
  have hw : Tendsto w l (𝓝 (pt.prodPair y z)) :=
    ((pt.prodHomeomorph Y Z).symm.continuous.tendsto _).comp (h.prodMk_nhds hz)
  choose p hp using fun i => show (u i, w i) ∈ Set.range (fun t : (pullback f g).pt ℂ =>
    ((pullback.fst f g).pt t,(pullback.snd f g).pt t)) from by
      rw [(IsPullback.of_hasPullback f g).range_pt]
      exact (pt.fst_prodPair ..).symm
  have e (i) : (pullback.snd f g).pt (p i) = w i := congrArg Prod.snd (hp i)
  obtain ⟨x,hx,ht⟩ := proper_aux (pullback.snd f g)
    (u := p) (hw.congr (fun i => (e i).symm)) (by
      intro a b hb
      obtain ⟨t,ht,r⟩ := test hb
      refine ⟨(prod.snd : Y ⨯ Z ⟶ Z).rawMap t, RegAt.map _ _ ?_, fun i => ?_⟩
      · rwa [← pt.support_pt, pt.snd_prodPair]
      · rw [e, ← pt.eval_pt, pt.snd_prodPair,r])
  refine ⟨(pullback.fst f g).pt x, ?_,
    (((pullback.fst f g).continuous_pt.tendsto x).comp ht).congr fun i =>
      congrArg Prod.fst (hp i)⟩
  rw [← pt.pt_comp, pullback.condition, pt.pt_comp,hx]
  exact pt.fst_prodPair ..

variable (f : X ⟶ Y) [UniversallyClosed f]

public theorem isProperMap_pt : IsProperMap (f.pt : X.pt ℂ → _) :=
  isProperMap_iff_ultrafilter.mpr ⟨f.continuous_pt, fun _ _ h => by
    simpa only [tendsto_id'] using proper_lift f (u := id) h⟩

public theorem isProperMap_an {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
    (w : f ≫ π' = π) : IsProperMap (f.an (s := s) w) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨f.continuous_an _, fun l y h => ?_⟩
  obtain ⟨x,hx,ht⟩ := proper_lift f (u := Subtype.val)
    ((continuous_subtype_val.tendsto y).comp h)
  exact ⟨⟨x,by rw [← w, pt.pt_comp, hx,y.2]⟩, Subtype.ext hx, by
    rw [← tendsto_id', tendsto_subtype_rng]
    exact ht⟩

public instance compactSpace_an (y : Y.pt ℂ) : CompactSpace (f.An y) :=
  isCompact_iff_compactSpace.mp (f.isProperMap_pt.isCompact_preimage isCompact_singleton)

end Hom
end AlgebraicGeometry.Scheme

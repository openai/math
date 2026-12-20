module

public import OAI.NumberTheory.ShaAV.MX.Arena
public import OAI.NumberTheory.ShaAV.MX.Bridge.Interpolate
public import OAI.NumberTheory.ShaFiniteness.Jets.RamTrack
public import OAI.NumberTheory.ShaFiniteness.Jets.PairTrack
import OAI.NumberTheory.ShaAV.Metric.Aff

/-!
# Spans of centers

Set up the spans for which paths will have common records:
a whole inertia circle, or a pair meeting at the horizontal prime.

At this input stage, we obtain order-zero records over the valuation
ring. On a circle we take integral affine ratios of the auxiliary
point; their conjugates are interpolable by hypothesis. For a pair
we just interpolate linearly using unramifiedness.

Adapts code and ideas from `ShaFiniteness.Jets.{RamTrack,PairTrack}`.
-/

noncomputable section
namespace SAV.MX.Bridge

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.ShaFiniteness.Jets.Record OAI.NumberTheory.RankCircuits EC

variable {X : AV} {I : Type*} {q : Nat.Primes}

public structure Span (A : DynData X) (e : ℂ ≃+* Cp q)
    (Y : I → Polynomial ℂ) (o : I) (z : I → X) : Prop where
  nodes : Nodes A.K e Y
  site : ∀ i, z i ∈ A.Z
  related : On e (terms ⊤ e (tip Y)) o (fun i => X.lift (z i - z o))

section ram

variable (A : DynData X)
variable {w : FinEmb A.K q} {τ : Gal(A.K/ℚ)} {e : ℂ ≃+* Cp q}

private lemma row_nodes (he : ∀ x : A.K, e x = w (τ x)) :
    Nodes A.K e (fun σ : Circle w τ => rowVar (A.h σ.val)) := by
  have hn (σ : Gal(A.K/ℚ)) : ‖e (A.h σ)‖ = 1 :=
    A.theta_unit _ ((e.toRingHom.comp A.K.val.toRingHom).comp (σ⁻¹ : Gal(A.K/ℚ)))
  have hc (σ : Circle w τ) : ‖e (A.h σ.val) - e (A.h τ)‖ < 1 := by
    have h := inertia_eval σ.property (A.h σ.val) (by rw [← he, hn])
    rw [he, he, norm_sub_rev]
    simpa [DynData.h] using h.1
  refine ⟨fun σ => mul_mem (polys.c ⟨(A.h _).property, (hn σ.val).le⟩)
    (add_mem (one_mem _) polys.x), fun σ ρ => ?_⟩
  change ‖e _‖ < 1
  have hc' := hc ρ
  rw [norm_sub_rev] at hc'
  simpa [tip, rowVar] using
    (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hc σ) hc')

public lemma ram_span [X.Standard] [X.Algebraic] [MetricKit]
    (hs : ∀ e : ℂ ≃+* Cp q, X.slack (.fin e) = 1)
    {z : Gal(A.K/ℚ) → X}
    (hz : ∀ σ, z σ ∈ A.Z)
    (hf : (∀ σ, IsInertia w (σ * τ⁻¹) → z σ = z τ) ∨ A.Follows w τ z) :
    ∃ e : ℂ ≃+* Cp q, (∀ x : A.K, e x = w (τ x)) ∧
      Span A e (fun σ : Circle w τ => rowVar (A.h σ.val)) (Circle.base w τ)
        (fun σ => z σ.val) := by
  rcases hf with h | ⟨e, he, L, _, a, ha, g, hg, hz', gen⟩
  · obtain ⟨e, he⟩ : ∃ e : ℂ ≃+* Cp q, ∀ x : A.K, e x = w (τ x) :=
      extendFinite (K := A.K) (w.comp τ)
    have hy := row_nodes A he
    refine ⟨e, he, hy, fun _ => hz _, ?_⟩
    have hc (σ : Circle w τ) : z σ.val = z τ := h σ.val σ.property
    simp only [hc, sub_self]
    exact On.const (hs e) hy.centers.top.plate (fun _ => trivial)
  · let y (σ : Circle w τ) := X.act (g σ.val) a
    have hb : y (Circle.base w τ) = a := ha.act hg
    have hy := row_nodes A he
    refine ⟨e, he, hy, fun _ => hz _, ?_⟩
    have hd (σ : Circle w τ) : z σ.val - z (Circle.base w τ).val = y σ + -a :=
      (hz' _ σ.property).2.trans (sub_eq_add_neg ..)
    simp only [hd, PV.Inf.lift_add]
    have hp := hy.centers.top.plate
    refine On.add (hs e) hp (A.defined.mono le_top) ?_ (.const (hs e) hp (fun _ => trivial))
    obtain ⟨j, hj⟩ := X.exists_peak (.fin e) a
    refine On.of_aff (hs e) (j := j) (by rwa [PV.lift_base, hb]) (fun k => ?_)
    obtain ⟨f, hf, heq⟩ := gen (X.aff a j k) (L.div_mem (ha k) (ha j)) (hj.aff_le k)
    refine ⟨f, polys.mem.mpr (fun i => ⟨trivial, hf i⟩), fun σ => ?_⟩
    have hgσ := (hz' _ σ.property).1
    simpa [lift_aff, y, PV.aff, hgσ.coord_act, tip, rowVar] using (heq _ σ.property).symm

end ram

section meet

private lemma pair_nodes (K : Amb) (e : ℂ ≃+* Cp q) :
    Nodes K e (pairNode q) := by
  refine ⟨?_, ?_⟩
  · rintro (_|_)
    · exact polys.x
    · exact add_mem polys.x (polys.c (natCast_mem ..))
  · have h : ‖(q.val : Cp q)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl
    rintro (_|_) (_|_) <;> simp [tip, pairNode, pair, World.v_fin, h]

open Polynomial hiding X in
private lemma pair_term (K : Amb) [NumberField K] [IsGalois ℚ K] {e : ℂ ≃+* Cp q}
    (hu : Unram K q) (x : Bool → ℂ)
    (hx : ∀ i, x i ∈ K)
    (hb : (World.fin e).v (x true) ≤ 1)
    (hc : (World.fin e).v (x false - x true) < 1) :
    x ∈ terms ⊤ e (tip (pairNode q)) := by
  let r := x false - x true
  have hn : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have hr : (World.fin e).v (r / q.val) ≤ 1 := by
    rw [map_div₀, div_le_one ((World.fin e).v.pos hn)]
    change ‖e _‖ ≤ ‖e _‖
    rw [map_natCast, cp_norm_p]
    exact hu.le_inv_p (e.toRingHom.comp K.val.toRingHom)
      (x := ⟨r, K.sub_mem (hx _) (hx _)⟩) hc
  refine ⟨C (x true) + C (r / q.val) * (C (q.val : ℂ) - Polynomial.X),
    add_mem (polys.c ⟨trivial, hb⟩) (mul_mem (polys.c ⟨trivial, hr⟩)
      (sub_mem (polys.c (natCast_mem ..)) polys.x)), ?_⟩
  rintro (_|_) <;> simp [tip, pairNode, pair, hn, r]

public lemma meet_span [X.Standard] [X.Algebraic] [MetricKit]
    (A : DynData X) {e : ℂ ≃+* Cp A.p} (hs : X.slack (.fin e) = 1)
    {z t : X} (hz : z ∈ A.Z) (ht : t ∈ A.Z)
    (hc : X.chord (.fin e) (z - t) 0 < 1) :
    Span A e (pairNode A.p) true (pair z t) := by
  have hm : ∀ i, pair z t i ∈ A.Z
    | false => hz
    | true => ht
  have hj := den_peak hs
  refine ⟨pair_nodes .., hm, On.of_aff hs (j := X.den)
    (by rw [PV.lift_base, sub_self]; exact hj) (fun k => ?_)⟩
  simp only [lift_aff, Algebra.algebraMap_self_apply]
  apply pair_term A.K A.unram
  · intro i
    have hr := A.defined.rat_sub (A.rat _ (hm i)) (A.rat _ (hm true))
    exact A.K.div_mem (hr _) (hr _)
  · rw [sub_self]
    exact hj.aff_le _
  · rw [sub_self, ← (World.fin e).v.map_neg, neg_sub]
    rw [X.chord_comm] at hc
    have h := hj.aff_sub_le_of_chord (y := z - t) (by simpa)
    rw [World.loss_ultra, one_mul] at h
    exact ((World.fin e).le_sup _ k).trans_lt (h.trans_lt hc)

end meet

end SAV.MX.Bridge

module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Bottom
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Furl
import OAI.NumberTheory.RankCircuits.XL.North.Global

/-!
# Completing the Galois descent of Kummer theory

Using Bottom rigidity, the q-coefficient action moves a distinguished
representative in a finite orbit. Thus the coefficients are algebraic.
This gives smoothness and descent of the coupled action on V from CX to
CV; also light representatives over fields of definition.


-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart North
open Nat (Primes)
open Filter Topology
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {p : Primes} {w v : V p} {B : ℝ} {σ : Gal(ℂ/ℚ)}
variable {N k : ℕ} {x y : X}

namespace FieldChart

variable [Weighted]

lemma Shield.diag (s : Shield N k w x) (σ : Gal(ℂ/ℚ)) :
    Shield N k (furl (Duo.diag cyclC σ) w) (diagAct σ x) where
  rep := companion_diag σ x ▸ s.rep.furl (Duo.diag cyclC σ)
  horiz := by rw [← companion_diag]; exact s.horiz.smul_full ⟨_,rfl⟩
  light := s.light.diagonal σ

lemma Cover.diag (c : Cover x B) (σ : Gal(ℂ/ℚ)) :
    Cover (diagAct σ x) B := by
  obtain ⟨m,hm,hx⟩ := full_cover x
  have : NeZero m := ⟨hm.ne'⟩
  intro γ
  have h : (Duo.rat cyclC (sgQ γ) * Duo.diag cyclC σ).ga =
      ig (sgK γ * KA.diagA (cyclC σ)) := by simp
  obtain ⟨δ,_,e⟩ := opposite_model m h
  rw [sgAct,← companion_diag,← companion_rat,← mul_smul,e x hx,far_diag]
  exact c δ

lemma Bottom.diag (b : Bottom N k w x B) (σ : Gal(ℂ/ℚ)) :
    Bottom N k (furl (Duo.diag cyclC σ) w) (diagAct σ x) B where
  toShield := b.toShield.diag σ
  cover := b.cover.diag σ
  clean := by rw [shine_diag,b.clean,map_one]
  minimal sy cy := by
    have s := sy.diag σ⁻¹
    rw [← furl_mul,map_inv,inv_mul_cancel,furl_one] at s
    simpa [far_diag] using b.minimal s (cy.diag σ⁻¹)

variable [Germs]

lemma Bottom.unique (hN : 3 ≤ N) (b : Bottom N k w x B) (d : Bottom N k w y B) :
    x = y := by
  have : NeZero N := ⟨by omega⟩
  exact b.rigid hN d.toShield d.cover d.clean
    ((b.minimal d.toShield d.cover).antisymm (d.minimal b.toShield b.cover))

lemma finite_bottom (p : Primes) (hN : 3 ≤ N) (k B) :
    Set.Finite {x | ∃ w : V p, Bottom N k w x B} := by
  have : NeZero N := ⟨by omega⟩
  let f (w : V p) := Classical.epsilon (fun x => Bottom N k w x B)
  apply ((finite_shield p N k).image f).subset
  rintro x ⟨w,b⟩
  exact ⟨w,⟨x,b.toShield⟩,
    Bottom.unique hN (Classical.epsilon_spec (show ∃ y, Bottom N k w y B from ⟨x,b⟩)) b⟩

lemma Bottom.based (hN : 3 ≤ N) (b : Bottom N k w x B) :
    x ∈ based (algebraicClosure ℚ ℂ).toSubfield := by
  refine mem_based.mpr fun i => mem_algebraicClosure_iff.mpr (algebraic_of_finite_orbit _ ?_)
  apply ((finite_bottom p hN k B).image (fun x => (qxp x).coeff i)).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨_,b.diag σ⟩,diagAct_coeff ..⟩

omit [Weighted] [Germs] in
lemma cxCV_eval {c : ℂ} (hc : IsAlgebraic ℚ c) :
    ∀ᶠ a in comap cxCV (𝓝 1), a.base c = c := by
  obtain ⟨z,rfl⟩ := descends QB (hc.tower_top QB)
  have h : Tendsto (fun a => resC a.base) (comap cxCV (𝓝 1)) (𝓝 1) :=
    (Duo.continuous_base.tendsto (1 : CV)).comp tendsto_comap
  filter_upwards [h.eventually (eventually_eval _ 1 z)] with a e
  rw [← arch_resC,e,AlgEquiv.one_apply]

lemma Bottom.smooth (hN : 3 ≤ N) (b : Bottom N k w x B) :
    ∀ᶠ a in comap cxCV (𝓝 1), a • x = x := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨s,hs,hc,hx⟩ := based_fin (b.based hN)
  have h : Tendsto Duo.ga (comap cxCV (𝓝 1)) (𝓝 1) :=
    (Duo.continuous_ga.tendsto (1 : CV)).comp tendsto_comap
  have f : ∀ᶠ a in comap cxCV (𝓝 1), ∀ c ∈ s, a.base c = c :=
    (eventually_all_finite hs).mpr fun _ hm =>
      cxCV_eval (mem_algebraicClosure_iff.mp (hc hm))
  filter_upwards [h.eventually ((Level.good_full N).isOpen_ga.mem_nhds (one_mem _)),f] with a ha e
  exact fiber_fixed ⟨b.horiz.mem,hx⟩ ha (fixed_closure e)

lemma furl_smooth (w : V p) :
    ∀ᶠ a in 𝓝 (1 : CV), ∀ b, cxCV b = a → furl b w = w := by
  obtain ⟨M,hM,r⟩ := at_cover w
  obtain ⟨k,x,hx,h⟩ := r.mono (dvd_mul_right M 3)
  obtain ⟨y,s⟩ := shield_of hx h
  have : NeZero (M*3) := ⟨by omega⟩
  obtain ⟨z,B,d⟩ := s.bottom
  rw [← eventually_comap]
  filter_upwards [d.smooth (by omega)] with b e
  have t := d.rep.furl b
  rw [e] at t
  exact t.unique d.rep (pp_nz p k)

lemma companionV_respects (p : Primes) : Respects (companionV p) :=
  respects_of_ker p fun a e w => (furl_smooth w).self_of_nhds a e

lemma furl_eq (a : CX) (w : V p) : furl a w = cxCV a • w := by
  obtain ⟨_,_,k,_,r,_⟩ := at_cover w
  exact (r.furl a).unique (companionV_respects p r a) (pp_nz p k)

end FieldChart

theorem globe [Weighted] [Germs] : Globe where
  toReturnLaw := returnLaw
  respects := companionV_respects
  smooth w := by
    filter_upwards [furl_smooth w] with b h
    obtain ⟨a,rfl⟩ := surjective_cxCV b
    rw [← furl_eq,h a rfl]

end OAI.NumberTheory.RankCircuits.XL.Analytic

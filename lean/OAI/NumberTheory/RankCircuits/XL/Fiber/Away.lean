module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Cover

/-!
# Away differences

A class fixed on sufficiently deep coefficient inertia can be
represented horizontally on some minimal page. An away motion
preserves the family of minimal pages (allowing target enlargement):
it commutes with that inertia. Moreover it preserves each sail.
Taking an away-difference thus gets rid of vertical obstructions
without leaving minimal pages, so the regularity there yields a
Cartier class.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

namespace Page

lemma mirror_frost (A : Page q) (e : d ≤ A.n) {τ : GLoc q}
    (fix : ∀ c ∈ A.K, rise q τ c = c) :
    mirror q τ ∈ ball q d := by
  have z := primitive_zeta (NeZero.ne (q.val ^ d))
  have h : resC (rise q τ) (zeta (q.val ^ d)) = zeta (q.val ^ d) := by
    apply arch.injective
    rw [arch_resC]
    exact fix _ (A.roots.of_dvd ((A.depth d).mpr e) _ (zeta_primitive _).pow_eq_one)
  rw [resC_rise,cycl_pow q _ z.pow_eq_one] at h
  simp only [mirror,mem_ball_entries,GL2.diagA_a,GL2.diagA_b,GL2.diagA_c,GL2.diagA_d,
    map_zero,map_one,and_true]
  exact root_injective z (h.trans (root_one z.pow_eq_one).symm)

variable [FiberAPI]

lemma bounded (g : Glacier.Bound q w) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.Minimal ∧ A.Round n f := by
  obtain ⟨d,t⟩ := g
  obtain ⟨N,nN,h⟩ := at_cover w
  obtain ⟨B,l,_⟩ := cofinal q (N*q.val ^ d)
    (mul_ne_zero nN.ne' (NeZero.ne _)) (frost q d)
  let A := B.bottom
  have e : d ≤ A.n := (A.depth d).mp ((dvd_mul_left ..).trans l)
  have z : OverField A.K w := by
    intro σ r
    obtain ⟨τ,i,rfl⟩ := rise_onto q σ (fun _ m => r _ (A.snow_le m))
    rw [← cxCV_diag]
    change cxCV (croon q τ) • w = w
    rw [croon_cv i]
    exact t τ i (A.mirror_frost e r)
  have hA : At A.M w := h.mono ((dvd_mul_right ..).trans l)
  obtain ⟨_,_,s,_⟩ := h
  obtain ⟨_,r,a⟩ := z.rep_fiber A.large A.roots hA s.kill
  exact ⟨_,.pow ..,_,r,A,B.bottom_min,a⟩

lemma Round.move {A B : Page q} (h : A.Round n f) {a : CX} (s : Sends a A.F B.F) :
    B.Round n (a • f) := by
  refine ⟨B.mem_F.mp (s h.memF),puff_ne _ h.ne,fun v hv => ?_⟩
  let r : Seat q := ⟨v,hv⟩
  obtain ⟨_,m,u⟩ := h.unit _ (r.push a⁻¹).place
  rw [Seat.push_inv_w,puff_div,smul_pow'] at u
  exact ⟨_,B.mem_F.mp (s (A.mem_F.mpr m)),u⟩

variable {a : CX}

lemma based_away (b : a.base = 1) (away : evG q a.ga = 1) (T : Terrace q)
    (m : f ∈ based T.K) : a • f ∈ based T.K := by
  rw [← T.quiet] at *
  intro g h
  obtain ⟨τ,i,e⟩ := T.guard_rise h
  have r : g = croon q τ := by unfold croon; rw [MonoidHom.comp_apply,e,h.1]
  have c : a*g = g*a := by
    refine Duo.ext ?_ (by simp [b])
    rw [Duo.mul_ga,Duo.mul_ga,r,croon_ga i, ← hereG_kin]
    exact semiconj_hereG q (by rw [away]; exact SemiconjBy.one_left _)
  rw [← mul_smul, ← c, mul_smul, m h]

lemma away_diff [MicAPI X] (g : Glacier.Bound q w)
    (b : a.base = 1) (away : evG q a.ga = 1) :
    cxCV a • w - w ∈ cart p q := by
  obtain ⟨n,o,f,r,A,m,t⟩ := bounded g
  obtain ⟨B,l,s⟩ := ((Filter.eventually_ge_atTop A).and (A.raise (harbor_base b))).exists
  have d : A ≤ B.bottom := ⟨l.1, (show A.toTerrace ≤ frost q A.n from m).trans
    (frost_mono (mono_n l))⟩
  have s' : Sends a A.F B.bottom.F := fun _ u => B.bottom.mem_F.mpr
    ⟨B.level (s u), based_away b away _ (B.bottom.coeff (mono d u))⟩
  have t' : B.bottom.Round n ((a • f)/f) :=
    (t.move s').div (t.mono (fiber_mono d.1 (Terrace.mono d.2)))
  have u : B.bottom.Mild n ((a • f)/f) := by
    refine t'.to_mild fun z => ⟨_,B.bottom.safe.box.one_mem,?_⟩
    rw [one_pow,mul_one,map_div₀]
    rw [← z.push_inv (harbor_base b),push_same _ (by simp [away])]
    exact div_self ((map_ne_zero _).mpr t.ne)
  exact (u.minimal B.bottom_min o.pos).cartier o ((r.smul a).sub r)

end Page

theorem differences [FiberAPI] [MicAPI X] (g : Glacier.Bound q w)
    (a : CV) (b : a.base = 1) (away : evG q a.ga = 1) :
    a • w - w ∈ cart p q := by
  have e : a.base = North.loc q 1 := by simp [b]
  rw [← gust_cv _ _ e]
  exact Page.away_diff g (map_one (rise q)) away

end OAI.NumberTheory.RankCircuits.XL.Fiber

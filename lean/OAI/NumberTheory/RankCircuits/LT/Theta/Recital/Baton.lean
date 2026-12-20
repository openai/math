module
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
import Mathlib.Analysis.Complex.Convex
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Gauss
public import OAI.NumberTheory.RankCircuits.LT.Amp.Clip
public import OAI.NumberTheory.RankCircuits.LT.Amp.UnitBank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Bank

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X)

/-- Like `induct`, requiring only the sends of the given point's own coordinates. -/
lemma induct_at {P : G → Prop} (one : P 1)
    (mul : ∀ x y, P x → P y → P (x*y))
    (closed : IsClosed {x | P x}) (g : G) (send : ∀ i, P (b.send i (b.get i g))) :
    P g := by
  refine closed.mem_of_tendsto (b.finite_clip g) (Eventually.of_forall fun s => ?_)
  change P _
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, b.clip_union (by simpa), clip_singleton]
    exact mul _ _ (send _) ih

end Bank

namespace Theta.Duet

structure Baton (t : Duet K L) where
  tc : AllComplex K
  χ : (Ade L)ˣ →* ℂ
  cont : Continuous χ
  fin : (Set.range χ).Finite
  prin : ∀ a, χ (Ade.diagU a) = 1
  nt : ∃ u, t.NAU u = 1 ∧ χ u ≠ 1
  res : ∀ᶠ p in cofinite, ∀ v : Spot K (some p),
    χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1

namespace Baton
variable {t : Duet K L} (b : t.Baton)

lemma χ_ne (h : (Ade L)ˣ) : b.χ h ≠ 0 :=
  ((Group.isUnit _).map b.χ).ne_zero

lemma lc : IsLocallyConstant b.χ := by
  have := b.fin.fintype
  exact (IsLocallyConstant.of_discrete Subtype.val).comp_continuous b.cont.rangeFactorization

lemma arch_spot (w : Spot L none) (u : w.Fˣ) : b.χ (w.place.postU u) = 1 := by
  have d := t.deg (w:=w) rfl
  rw [b.tc] at d
  have h : w.deg = 2 := by rcases w.arch_cases with a|a <;> omega
  let f := w.cplx h
  let g := Units.map (f.symm : ℂ →+* w.F).toMonoidHom
  have c : Continuous g := by
    apply Units.continuous_map
    change Continuous f.symm
    rw [(w.cplx_isometry h).isEmbedding.continuous_iff]
    simpa [Function.comp_def,f] using (@continuous_id' ℂ _)

  let x := Units.map (f : w.F →+* ℂ).toMonoidHom u
  have e : g x = u := Units.ext (f.symm_apply_apply _)
  have := (b.lc.comp_continuous
    (w.place.continuous_postU.comp c)).apply_eq_of_preconnectedSpace x 1
  simpa [e] using this

structure Clean (p : Primes) : Prop where
  good : Good L p
  res : ∀ v : Spot K (some p),
    b.χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1
  unram : ∀ (w : Spot L (some p)) (u : w.Fˣ), ‖u.val‖ = 1 → b.χ (w.place.postU u) = 1

lemma clean : ∀ᶠ p in cofinite, b.Clean p := by
  let bank := Ade.placeU L
  obtain ⟨W,⟨hw,late⟩,sub⟩ :=
    (bank.basis_box 1).mem_iff.mp ((b.lc {1}).mem_nhds (map_one _))
  rw [Place.cofinite_iff, cofinite_row] at late
  filter_upwards [late, b.res, good_late L] with p hp hr hg
  refine ⟨hg,hr,fun w u h => sub (a:=bank.send w.place u) ?_⟩
  intro i
  by_cases hi : i = w.place
  · subst i
    rw [bank.get_send,hp]
    change u ∈ w.ballU
    rwa [Spot.ballU_some, Spot.intU_iff]
  · rw [bank.get_send_of_ne hi]
    simpa using mem_of_mem_nhds (hw i)

private lemma radius_aux (p : Primes) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (b.Clean p → R = 1) ∧
      ∀ (w : Spot L (some p)) (u : w.Fˣ), ‖u.val‖ = 1 → dist u.val 1 ≤ R →
      b.χ (w.place.postU u) = 1 := by
  by_cases h : b.Clean p
  · exact ⟨1,one_pos,le_rfl,fun _ => rfl,fun w u hu _ => h.unram w u hu⟩
  have e (w : Spot L (some p)) : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ u : w.Fˣ, dist u.val 1 ≤ R →
      b.χ (w.place.postU u) = 1 := by
    have k := ((b.lc {1}).preimage w.place.continuous_postU).mem_nhds (x:=1) (by simp)
    rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.nhds_eq_comap] at k
    obtain ⟨δ,d,s⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.mp k
    filter_upwards [ge_mem_nhds d] with R l u hu
    exact s (a:=u) (hu.trans l)
  obtain ⟨R,⟨k,l⟩,d⟩ := (((eventually_all.mpr e).and
    (ge_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Set.Ioi 0))).exists
  exact ⟨R,d,l,(fun hh => (h hh).elim),fun w u _ => k w u⟩

@[no_expose] def radius (p : Primes) := (b.radius_aux p).choose

lemma radius_pos (p : Primes) : 0 < b.radius p := (b.radius_aux p).choose_spec.1

variable {b} in
lemma Clean.radius (h : b.Clean p) : b.radius p = 1 := (b.radius_aux p).choose_spec.2.2.1 h

lemma small (u : (Ade L)ˣ) (hu : t.NAU u = 1)
    (h : ∀ (p : Primes) (v : Spot K (some p)), dist (t.ear v u) 1 ≤ b.radius p) :
    b.χ u = 1 := by
  refine (Ade.placeU L).induct_at (P:=fun x => b.χ x = 1) (map_one _)
    (fun x y hx hy => by rw [map_mul,hx,hy,one_mul])
    (isClosed_eq b.cont continuous_const) u ?_
  rintro ⟨_|p,w⟩
  · exact b.arch_spot ..
  let v := w.under t.i
  let i : t.Over v := ⟨w,rfl⟩
  obtain ⟨-,l,-,rad⟩ := (b.radius_aux p).choose_spec
  have e : (w.place.readU u).val = t.ear v u i := (t.ear_apply v u i).symm
  refine rad w (w.place.readU u) ?_ (by rw [e]; exact (dist_le_pi_dist _ _ i).trans (h p v))
  have k : ‖t.ear v u‖ ≤ 1 := by
    simpa using (IsUltrametricDist.dist_triangle_max (t.ear v u) 1 0).trans
      (max_le ((h p v).trans l) (by simp))
  have mul : t.ear v u * t.bar v (t.ear v u) = 1 := by
    have n : t.NA u = 1 := congrArg Units.val hu
    rw [← ι_q,q_ear,n,map_one,map_one]
  rw [e]
  apply le_antisymm ((norm_le_pi_norm _ i).trans k)
  change 1 ≤ ‖t.ear v u i‖
  calc
    1 = ‖t.ear v u i * t.bar v (t.ear v u) i‖ := by rw [← Pi.mul_apply,mul]; simp
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ i).trans
        (by rwa [norm_bar]))


lemma postU_triv (v : Spot K r) (u : (t.J v)ˣ)
    (h : ∀ (w : t.Over v) (a : w.val.Fˣ), a.val = u.val w →
      b.χ (w.val.place.postU a) = 1) :
    b.χ (t.postU v u) = 1 := by
  let a (w : t.Over v) : w.val.Fˣ :=
    Units.map (Pi.evalMonoidHom _ w) u
  have e : t.postU v u = ∏ w : t.Over v, w.val.place.postU (a w) := by
    refine Units.ext ?_
    change _ = Units.coeHom _ _
    rw [map_prod]
    exact t.post_def v u
  rw [e,map_prod]
  exact Finset.prod_eq_one (fun w _ => h w _ rfl)

lemma arch (v : Spot K none) (u : (t.J v)ˣ) : b.χ (t.postU v u) = 1 :=
  b.postU_triv v u (fun _ _ _ => b.arch_spot ..)

variable {b} in
lemma Clean.postU (h : b.Clean p) (v : Spot K (some p))
    (u : (t.J v)ˣ) (hu : ∀ w, ‖u.val w‖ = 1) :
    b.χ (t.postU v u) = 1 :=
  b.postU_triv v u (fun w _ e => h.unram _ _ (by rw [e]; exact hu w))

end Baton
end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT

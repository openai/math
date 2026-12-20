module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Quartic
public import OAI.NumberTheory.RankCircuits.LT.Outer.Climb
public import OAI.NumberTheory.RankCircuits.LT.Outer.Rider
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam
import OAI.NumberTheory.RankCircuits.XL.Sys.Chime

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {L : Type} [Field L] [NumberField L]
variable {J : Type} [Field J] [NumberField J]

/-- Local restriction and prescribed dihedral Satake trace. -/
structure Fed (o : Oct) (t : Flight L J) (χ : (Ade J)ˣ →* ℂ) (p : Primes) : Prop where
  res (v : Spot L (some p)) :
    χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1
  sat (v : Spot L (some p)) (w : Spot J (some p)) (h : w.under t.i = v) :
    o.tr (fr p ^ v.deg) = if t.Split v then χ w.P + (χ w.P)⁻¹ else 0

/-- Idelic character ready for input to theta.
The witness will be used for ray primes too. -/
structure Harness (o : Oct) (t : Flight L J) (χ : (Ade J)ˣ →* ℂ) : Prop where
  cont : Continuous χ
  fin : (Set.range χ).Finite
  prin : ∀ a, χ (Ade.diagU a) = 1
  witness : ∃ x, t.NAU x = 1 ∧ χ x = -1
  fed : ∀ᶠ p in cofinite, Fed o t χ p

namespace Harness

private structure Heard (o : Oct) (a : Emb J) (χ : (Ade J)ˣ →* ℂ) (p : Primes) : Prop where
  good : Good J p
  hear (g : GQ) {w : Spot J (some p)} (e : Spot.of (some p) (g • a) = w) :
    χ w.P = o.tone (g⁻¹ * fr p ^ w.deg * g)

variable {o : Oct} {a : Emb J}

private lemma artin [CFT.Global] (top : a.den = o.axle) (ac : AllComplex J) :
    ∃ χ : (Ade J)ˣ →* ℂ, Continuous χ ∧ (Set.range χ).Finite ∧
      (∀ x, χ (Ade.diagU x) = 1) ∧ ∀ᶠ p in cofinite, Heard o a χ p := by
  let ψ : a.den →* ℂ :=
    { toFun := fun g => o.tone g
      map_one' := o.tone_one (map_one _)
      map_mul' := fun g h => o.tone_mul (top.le g.prop) (top.le h.prop) }
  have c : Continuous ψ :=
    ((o.local_rho.comp (fun c : Cube => glow (o.cantor.val c))).continuous).comp
      continuous_subtype_val
  have frange : (Set.range ψ).Finite :=
    (Set.finite_range (fun c : Cube => glow (o.cantor.val c))).subset (by
      rintro _ ⟨g,rfl⟩; exact ⟨o.ρ g,rfl⟩)
  obtain ⟨χ,cont,fin,prin,ev⟩ := CFT.Global.artin ac a ψ c frange
  refine ⟨χ,cont,fin,prin,?_⟩
  filter_upwards [ev, good_late J] with p e good
  refine ⟨good, ?_⟩
  rintro g _ rfl
  exact (e g).choose_spec

variable {χ : (Ade J)ˣ →* ℂ} {p : Primes} {t : Flight L J}

private lemma label (a : Emb J) (w : Spot J (some p)) :
    ∃ g : GQ, Spot.of (some p) (g • a) = w := by
  obtain ⟨b,rfl⟩ := Spot.of_surjective w
  obtain ⟨g,rfl⟩ := a.trans b
  exact ⟨g,rfl⟩

private def Reverse (t : Flight L J) (χ : (Ade J)ˣ →* ℂ) (p : Primes) : Prop :=
  ∀ w : Spot J (some p), χ (w.under t.job).P = (χ w.P)⁻¹

private lemma reverse (top : a.den = o.axle)
    (sent : ∃ h ∈ o.quats, h ∉ o.axle ∧ a.comp t.job = h • a)
    (f : Heard o a χ p) :
    Reverse t χ p := by
  obtain ⟨h,m,n,s⟩ := sent
  intro w
  obtain ⟨g,e⟩ := label a w
  have e' : Spot.of (some p) ((g*h) • a) = w.under t.job := by
    rw [← e,Spot.under_of,Emb.smul_comp,s,mul_smul]
  have d : (w.under t.job).deg = w.deg :=
    (t.deg (t.under_job_i w)).trans (t.deg rfl).symm
  have hg : g⁻¹ * fr p ^ w.deg * g ∈ o.axle := by
    rw [← top, ← a.den_smul,← e]
    exact f.good.fix_deg _
  rw [f.hear _ e,f.hear _ e',d, ← o.tone_conj m n hg]
  simp only [mul_inv_rev,mul_assoc]

private lemma table (l : Land L o.quats) (top : a.den = o.axle) (two : t.d = 2)
    (f : Heard o a χ p) {v : Spot L (some p)} {w : Spot J (some p)}
    (h : w.under t.i = v) :
    if t.Split v then χ w.P + (χ w.P)⁻¹ = o.tr (fr p ^ v.deg)
    else χ w.P = -1 ∧ o.tr (fr p ^ v.deg) = 0 := by
  obtain ⟨g,e⟩ := label a w
  let s := g⁻¹ * fr p ^ v.deg * g
  have m : s ∈ o.quats :=
    (normal_conj _ _ _).mpr ((l.deg (f.good.under t.i) v _).mpr dvd_rfl)
  have sp : t.Split v ↔ s ∈ o.axle := by
    have j := t.split_iff_fix f.good (g • a) (v := v) (by rw [← Spot.under_of,e,h])
    unfold s; rw [← top,← a.den_smul]; exact j
  have trace : o.tr (fr p ^ v.deg) = o.tr s := by
    unfold s; rw [o.spell.comm (_ * _), mul_inv_cancel_left]
  rw [f.hear _ e,t.deg h,trace]
  split
  · next yes =>
      rw [Flight.stretch,ite_eq_left yes,mul_one]
      exact o.tone_trace (sp.mp yes)
  · next no =>
      have n := mt sp.mpr no
      refine ⟨?_,o.tr_quarter (o.off_quarter m n)⟩
      rw [Flight.stretch,ite_eq_right no,two,pow_mul,
        show g⁻¹ * (fr p ^ v.deg)^2 * g = s^2 by unfold s; simp [sq,mul_assoc]]
      exact o.tone_neg (o.off_square m n)

private lemma fed_at (l : Land L o.quats) (top : a.den = o.axle) (two : t.d = 2)
    (f : Heard o a χ p) (rev : Reverse t χ p) :
    Fed o t χ p where
  res v := by
    obtain ⟨w,h⟩ := Spot.under_surjective t.i v
    split
    · next yes =>
        rw [t.map_P_split two h yes,map_mul,rev w]
        exact mul_inv_cancel₀ (Group.isUnit w.P |>.map χ |>.ne_zero)
    · next no =>
        rw [t.map_P_nonsplit h no]
        exact (ite_eq_right no ▸ table l top two f h).1
  sat v w h := by
    have := table l top two f h
    split at this
    · rw [ite_eq_left ‹_›]; exact this.symm
    · rw [ite_eq_right ‹_›]; exact this.2

private lemma find_witness [Chebot] (top : a.den = o.axle)
    (ev : ∀ᶠ p in cofinite, Heard o a χ p ∧ Reverse t χ p) :
    ∃ x, t.NAU x = 1 ∧ χ x = -1 := by
  have near : ∀ᶠ h in 𝓝 o.spike, o.ρ h = o.ax :=
    (IsLocallyConstant.iff_eventually_eq _).mp o.local_rho o.spike
  obtain ⟨p,u,ax,f,rev⟩ := Sys.choose_conjFr o.spike near ev
  have eq : o.ρ ((u⁻¹)⁻¹ * fr p * u⁻¹) = o.ax := by rw [inv_inv]; exact ax
  have hg : (u⁻¹)⁻¹ * fr p * u⁻¹ ∈ o.axle := by
    change o.ρ _ ∈ o.spoke; rw [eq]; exact o.ax_spoke
  let w := Spot.of (some p) (u⁻¹ • a)
  have d : w.deg = 1 := by
    rw [← top, ← a.den_smul] at hg
    apply Nat.eq_one_of_dvd_one
    rw [← f.good.fix_iff, pow_one]
    exact hg
  refine ⟨w.P / (w.under t.job).P, ?_, ?_⟩
  · rw [map_div,t.NAU_P (t.under_job_i w),t.NAU_P rfl,div_self']
  · rw [map_div,rev w,div_inv_eq_mul,
      f.hear (w := w) _ rfl,d,pow_one,← sq]
    exact o.tone_sq hg (eq.symm ▸ o.quarter_ax)

end Harness

open Harness in
theorem Land.harness [Chebot] [CFT.Global] {o : Oct} (l : Land L o.quats) :
    ∃ (J : Type) (_ : Field J) (_ : NumberField J) (t : Flight L J),
      t.d = 2 ∧ AllComplex J ∧ ∃ χ, Harness o t χ := by
  obtain ⟨J,f,n,a,top⟩ := Emb.nest o.axle o.axle_open
  have ac := allComplex ((top.le.trans o.axle_quats).trans o.quats_inside)
  obtain ⟨t,two,sent⟩ := l.last top
  obtain ⟨χ,cont,fin,prin,ev⟩ := artin top ac
  refine ⟨J,f,n,t,two,ac,χ,cont,fin,prin,find_witness top ?_,?_⟩
  · exact ev.mono fun _ h => ⟨h,reverse top sent h⟩
  · exact ev.mono fun _ h => fed_at l top two h (reverse top sent h)

end OAI.NumberTheory.RankCircuits.LT.Outer

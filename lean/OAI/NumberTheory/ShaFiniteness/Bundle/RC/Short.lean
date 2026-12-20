module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Budget
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

/-!
# A shrink at finite depth supported on finitely many primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X : C.Obj} {X' X₀ : HPrime → H.Obj}
variable {a : R.Bundle X X'} {a₀ : R.Bundle X X₀}
variable {i : ∀ p, X₀ p ⟶ₕ X' p} {s : Scale}

namespace RC

structure ShortShrink (a : R.Bundle X X') (a₀ : R.Bundle X X₀)
    (i : ∀ p, X₀ p ⟶ₕ X' p) : Prop extends a.Shrink a₀ i ⊥ where
  brief (p : Nat.Primes) : Brief (i ★(p)).range
  support : ∃ ps : Finset Nat.Primes,
    ∀ p ∈ t.pays, (∀ q ∈ ps, p ≠ ★(q)) → (i p).range = ⊤

namespace ShortShrink

theorem mk' (h : a.Shrink a₀ i s)
    (br : ∀ p : Nat.Primes, Brief (i ★(p)).range)
    (ps : Finset Nat.Primes)
    (supp : ∀ p ∈ t.pays, (∀ q ∈ ps, p ≠ ★(q)) → (i p).range = ⊤) :
    ShortShrink a a₀ i :=
  ⟨h.mono bot_le,br,ps,supp⟩

variable (h : ShortShrink a a₀ i)
include h

def ps (h : ShortShrink a a₀ i) := h.support.choose

theorem off {p : Nat.Primes} (pay : ★(p) ∈ t.pays) (hp : p ∉ h.ps) :
    (i ★(p)).range = ⊤ :=
  h.support.choose_spec _ pay fun _ hq e => hp ((std_injective e).symm ▸ hq)

theorem pole : a₀.pole a (HX.Hom.id X) ≤ₐ[2] (0 : G.R) := by
  rtrop only [h.pole_zero]

section
variable [C.Compact] [R.Graded]

theorem d_le (U : X.Sub) : a₀.d U ≤ₐ[2] a.d U := by
  have t := a₀.grade a (HX.Hom.id X) U ⊥
  rw [HX.Hom.id_stop,HX.Hom.id_pass,inf_bot_eq,sup_bot_eq,a.d_bot,a₀.d_bot] at t
  rtrop only [t,h.pole_zero]

theorem le_d (U : X.Sub) : a.d U - a.fee i ⊤ ≤ₐ[2] a₀.d U := by
  have t := a₀.grade a (HX.Hom.id X) ⊤ U
  rw [HX.Hom.id_stop,HX.Hom.id_pass,top_inf_eq,top_sup_eq,a.d_top,a₀.d_top] at t
  rtrop only [t,h.pole_zero,h.volume]
end

variable [R.Sound]

theorem st_fee {loc : ∀ v, Tower (W.motion v)}
    (k : ∀ v, (P.hot v).Link (X' (std v.1)) (loc v)) :
    HasSt (a.fee i ⊤)
      (∑ v ∈ branches K h.ps,
        wt v * gap (k v).base ((k v).lat (i (std v.1)).range)) := by
  have e : a.fee i ⊤ =
      ∑ p ∈ h.ps, (a.red ★(p) ⊤).leak (i ★(p)).range := by
    refine sumOn_eq (h.toShrink.legal_wear_p ⊤) std_injective h.ps (fun p _ => P.pays p) ?_
    intro p hp hs
    rw [Curve.Bundle.wear, h.support.choose_spec p hp hs]
    exact HX.Obj.Sub.leak_eq_zero.mpr le_top
  rw [e]
  refine V.st_sum_leak P.weight h.ps (fun p => a.red ★(p) ⊤) (fun p => (i ★(p)).range) ?_
  intro v _
  rw [a.red_top (V.has v.1)]
  exact (k v).lat_st brief_top (h.brief v.1)


theorem fee_bound [R.IsFree] (P : RCPortal V W) (d : X.dim ≼ 1) :
    a.fee i ⊤ ≼ 1 := by
  have bar (p : Nat.Primes) : Bar (G.res t.bar) (X' ★(p)) :=
    ⟨_,a.free (V.has p),d⟩
  exact (h.st_fee (fun v => (P.hot v).root _ (bar v.1))).bdd

end ShortShrink

variable [C.Compact] [R.Graded] [R.IsFree]

theorem Fits.larger (hf : Fits a₀) (P : RCPortal V W) (h : ShortShrink a a₀ i) : Fits a := by
  obtain ⟨c,hc,k⟩ := hf.upper
  have b := h.fee_bound P hf.dim
  refine ⟨hf.dim,?_,c + a.fee i ⊤,by trop,fun U => ?_⟩
  · rtrop only [hf.vol,h.volume,b]
  trop only [k U,h.le_d U]

theorem Fits.smaller (hf : Fits a) (P : RCPortal V W) (h : ShortShrink a a₀ i) : Fits a₀ := by
  obtain ⟨c,hc,k⟩ := hf.upper
  refine ⟨hf.dim,?_,c,hc,fun U => (h.d_le U).trans (k U)⟩
  rtrop only [hf.vol,h.volume,h.fee_bound P hf.dim]

end OAI.NumberTheory.ShaFiniteness.RC

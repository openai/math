module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Address
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Padded

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Plan

variable (p : Plan K)

def targetCenter (i) (l) (m : N → p.M) := p.center i (m l)
def aim (i) (m : N → p.M) (l) := p.goal i (m l)


variable [Fintype N]

/-- Raw source before protocol. -/
structure Raw (P : Setup F S) (ι : K →+* F) (N : Type) [Fintype N] where
  s : p.I → Finset (N → 𝓞 K)
  letters (i) : HR.Alphabet (p.w i) (p.prec i) (s i)
  x : Desk P (Coupon.Symbols s (N → p.M))
  ok : Coupon.DeskOK ι p.band p.w p.prec p.targetCenter x

/-- Lane period needed for a raw source. -/
def period := ∏ i, ∏ σ, HR.spanN (p.prec i σ)

instance : NeZero p.period := ⟨(Finset.prod_pos fun _ _ =>
  Finset.prod_pos fun _ _ => HR.spanN_pos _).ne'⟩

def Available (P : Setup F S) (ι : K →+* F) :=
  ∀ (N : Type) [Fintype N], p.period ∣ Fintype.card N → Nonempty (p.Raw P ι N)


theorem available (P : Setup F S) [Gaussian P] (ι : K →+* F) :
    ∃ T : ℝ, ∀ p : Plan K, (∀ i, T + p.B ≤ p.w i) → p.Available P ι := by
  obtain ⟨T,_,g⟩ := Gaussian.coupon (P := P) ι
  refine ⟨T,fun p b N _ div => ?_⟩
  have d (i σ) : HR.spanN (p.prec i σ) ∣ Fintype.card N := by
    apply dvd_trans _ div
    unfold period
    exact dvd_trans (Finset.dvd_prod_of_mem (fun σ => HR.spanN (p.prec i σ)) (Finset.mem_univ σ))
      (Finset.dvd_prod_of_mem (fun i => ∏ σ, HR.spanN (p.prec i σ)) (Finset.mem_univ i))
  obtain ⟨s,l,x⟩ := g p.band p.w p.prec p.good.ratio p.good.lo p.good.symm d
    (fun i σ => (add_le_add le_rfl (p.good.hi i σ)).trans (b i))
  obtain ⟨x,o⟩ := x p.targetCenter
  exact ⟨s,l,x,o⟩

namespace Raw
variable {p} {ι : K →+* F} (a : p.Raw P ι N)

abbrev alphabet := Coupon.Symbols a.s (N → p.M)
def msg (z : a.alphabet) := z.1
def reading (i) (z : a.alphabet) (l) := Coupon.reading p.targetCenter i l z
def hum (i) (z : a.alphabet) := (z.2 i).val

theorem read (i z l) :
    a.reading i z l = p.center i (a.msg z l) + a.hum i z l := rfl

theorem marked (i) : Mark ι (p.band i) 1 a.x (a.reading i) :=
  fun l => PowerTag.one_iff.mpr (a.ok.tag i l)


theorem inj : Function.Injective (fun z => (a.msg z,fun i => a.hum i z)) := by
  intro z y e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  exact Prod.ext h (funext fun i => Subtype.ext (congrFun k i))

theorem inj_reading : Function.Injective (fun z => (a.msg z,fun i => a.reading i z)) := by
  intro z y e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  refine a.inj (Prod.ext h (funext fun i => funext fun l => ?_))
  have f : a.reading i z l = a.reading i y l := congrFun (congrFun k i) l
  rw [a.read,a.read,h] at f
  exact add_left_cancel f

theorem bound (i z l) (σ : Arch K) :
    ‖σ (↑(a.reading i z l - p.center i (a.msg z l)) : K)‖ ≤ exp (p.w i + p.prec i σ) := by
  rw [a.read,add_sub_cancel_left]
  exact (a.letters i).bound_norm (z.2 i).property σ (p.good.symm i σ) l

theorem noise (i) : p.Noise i (a.hum i) := by
  refine ⟨fun z => (a.letters i).rms (z.2 i).property,?_⟩
  intro z l σ
  apply ((a.letters i).bound (z.2 i).property σ l).trans
  unfold wall
  lcash only [p.good.hi i σ]

end Raw
end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits

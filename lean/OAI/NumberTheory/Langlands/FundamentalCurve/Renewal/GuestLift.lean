module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Recognize
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Lift from the renewal formula

Recognizable vectors lift to horizontal height by sharp pairing
and concentration of moving averages.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith
attribute [local instance] InnerProductSpace.complexToReal

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {d : Type} [Fintype d]

namespace Guest

variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d}
variable (h : Guest l m s F)
include h

theorem bound (w : ℝ) {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass)
    (x : d → GaussRat) :
    ‖s.vec (F.slot w f) (GaussRat.toComplex ∘ x)‖ ^ 2 ≤
      (f.moment / f.mass) * F.shift (Width.sq x) := by
  obtain ⟨M,hM⟩ := h.valid.score.repr
  let := (h.ball false).coherent
  refine ((h.facts.horizontal w hf hp).norm_sq_le (h.ball false).valid _).trans_eq ?_
  rw [h.facts.slot_gram M hM w hf hp]
  have e := hM (Width.sq x)
  rw [Width.complex_sq, Width.sq_val, ← dir] at e
  rw [e, mul_div_assoc, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_comm]

variable (c : Bool)
local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c
local notation "plate" => panel F m c

theorem lift (w : ℝ) (x : d → GaussRat)
    {a : TimeGroup G → s.H} (hc : Continuous a)
    (hn : ∀ z, ‖a z‖ ^ 2 = z.scale * F.shift (Width.sq x))
    (D : Set s.H)
    (ha : ∀ z, a z ∈ (Submodule.span ℝ D).topologicalClosure)
    (pairs : ∀ {f}, l.SlotOK 0 f → 0 < f.mass →
      HasPairings f (s.vec (F.slot w f) (GaussRat.toComplex ∘ x)) a D)
    {g} (tip : l.Tip g 1) :
    ∃ v : V, ∀ z, a z = ((V).ride z v).val := by
  let j : V →ₗᵢ[ℂ] s.H := (m.height s c).subtypeₗᵢ
  let y := GaussRat.toComplex ∘ x
  let b n := mark (plate w (g n)) y
  have ok z n := h.right (tip.ok n) z
  have pos z n : 0 < ((g n).right z).mass := by simpa using tip.pos n
  have e z n : j ((V).ride z (b n)) = s.vec (F.slot w ((g n).right z)) y := by
    rw [show (V).ride z (b n) = _ from h.ride c w (tip.ok n) (tip.pos n) z y]
    exact h.mark_eq c w (ok z n) (pos z n) y
  obtain ⟨v,_,k⟩ := recognize_orbit g j (V).ride (V).ride_one hc D ha _ hn
    pos tip.support b
    (fun z n => by rw [e]; exact pairs (ok z n) (pos z n))
    (fun z n => by rw [e]; exact h.bound w (ok z n) (pos z n) x)
  exact ⟨v,k⟩

end Guest

variable {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G}
variable {close : Bool}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [S.NeutralTensor]
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}
variable {F : Parade Q L G d} {D : Raise I m close d}

theorem Host.lift (h : Host l' m' s') (k : D.Renews p l' m' s' F)
    (x : d → GaussRat) (a : TimeGroup G → s'.H)
    (hc : Continuous a)
    (hn : ∀ z, ‖a z‖ ^ 2 = z.scale * D.r (Width.sq x))
    (ha : ∀ z, a z ∈ (Submodule.span ℝ
      {v | D.Reference p s' x v (fun z' => ⟪a z', v⟫_ℝ)}).topologicalClosure)
    (c : Bool) :
    ∃ v : m'.height s' c, (v : s'.H) = a 1 ∧ ∀ z,
      a z = (Real.sqrt z.scale : ℂ) •
        (show m'.height s' c from (m'.heightRep s' c).ρ z⁻¹ v).val := by
  obtain ⟨g,t⟩ := h.tip
  obtain ⟨v,e⟩ := (h.guest k.toValid).lift c 0 x hc (by rw [k.shift_eq]; exact hn) _ ha
    (fun hf hp _ hy => k.mixed hy 0 hf hp) t
  refine ⟨v,?_,fun z => e z⟩
  rw [e, HilbRep.ride_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

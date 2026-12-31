module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Pennant

/-! Clearing sections: a finite sum of separable tests. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [PhaseLaws]




abbrev Half := Unit → DeckMod

def point (x : Half) := origin x ()

def split (r : Addr) := Sum.elim (origin (r ∘ Sum.inl)) (origin (r ∘ Sum.inr))

def pass (j) (r : Addr) :=
  hi.c (split r) * σ j (point (r ∘ Sum.inl) + -point (r ∘ Sum.inr))

omit [UnaryLaws] in
lemma pass_fire [TorsionLaws] (r) : ∃ j, pass j r ≠ 0 :=
  let ⟨_,h⟩ := fire (point (r ∘ Sum.inl) + -point (r ∘ Sum.inr))
  ⟨_,mul_ne_zero (hi.ne _) h⟩

lemma pass_box (i j) :
    ∃ l r : Fin 4 → Half → K0, light i * pass j = ∑ k, box (l k) (r k) := by
  let f (y : Half) : code 4 0 := ⟨_,orthogonal (point y) (-point y) i j (neg_neg _).symm⟩
  let e : Module.Basis (Fin 4) K0 (code 4 0) :=
    Module.finBasisOfFinrankEq _ _ (UnaryLaws.finrank (by decide : (0:ℤ)<4) _)
  refine ⟨fun k x => (e k).val (point x),fun k y => e.repr (f y) k,?_⟩
  funext r
  have he : redV (split r) = r := by
    funext d
    cases d with
    | inl d => exact congrFun (red_origin (r ∘ Sum.inl)) d
    | inr d => exact congrFun (red_origin (r ∘ Sum.inr)) d


  have h := light_red i (split r)
  rw [he] at h
  rw [Pi.mul_apply,h,pass,← mul_assoc,div_mul_cancel₀ _ (hi.ne _), Finset.sum_apply]
  change (f _).val _ = _
  simp only [box, mul_comm _ (e.repr _ _)]
  simpa [-Module.Basis.sum_repr,Finset.sum_apply] using!
    (congrFun (congrArg Subtype.val (e.sum_repr (f (r ∘ Sum.inr)))) (point (r ∘ Sum.inl))).symm


namespace Pennant

omit [UnaryLaws]
variable {C : Ac.{0}} [Space C] {X Y : C} (p : Pennant X Y)

def relay := p.leave ≫ₐ p.insert pass

lemma relay_eq :
    p.relay = ∑ i, ∑ j,
      p.on.proj i ≫ₐ p.g.mark (light i * pass j) ≫ₐ p.on.incl j := by
  rw [relay,leave,read,insert,Mor.sum_seq]
  simp_rw [Mor.seq_sum]
  simp only [← Grid.mark_mark,Mor.seq_assoc]

lemma ker_relay [TorsionLaws] [Abel C] [Measured C] : p.relay.ker = p.enter.range := by
  obtain ⟨_,h,-⟩ := p.dual pass pass_fire
  rw [p.seq.range,relay]
  apply Sb.ext
  intro x
  simp only [Mor.mem_ker,Mor.seq_apply]
  constructor
  · intro e
    rw [← Mor.aid_apply (p.leave x), ← h, Mor.seq_apply, e, Mor.map_zero]
  · intro h; rw [h,Mor.map_zero]

end Pennant

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

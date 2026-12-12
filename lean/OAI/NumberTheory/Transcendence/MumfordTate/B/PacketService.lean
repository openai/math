module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketStamp
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketRoot
import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting

/-!
# Obtaining regular arithmetic covers
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence
open Curves Function

namespace MeasureET.TraceKit.SheetTrace

variable {L : Line ℚ} {a : ℚ} {K : TraceKit L a}
variable {I : Type} {act : K.Γ →* Equiv.Perm I} {A : Cover L}

public lemma card (t : K.SheetTrace act A) : A.deg = Nat.card I := by
  rw [Nat.card_congr (t.atPath K.start), Nat.card_eq_fintype_card]
  exact (A.card_fiber K.base.ok).symm

public lemma regular [Group I] [Finite I] (t : K.SheetTrace act A)
    (h : ∀ s i, act s i = act s 1 * i) :
    A.Regular := by
  choose f hf using fun j : I => t.realize_end (· * j) (fun s i => by
    rw [h s i, h s (i*j), mul_assoc])
  refine ⟨Cover.Splits.splitBy (f := f) ?_ (Finite.equivFinOfCardEq t.card.symm),
    t.card.trans_ne (Nat.card_pos (α := I)).ne'⟩
  intro F _ _ ι x p
  have : CharZero F := ⟨fun m n h => Nat.cast_injective
    (ι.injective (by rwa [map_natCast,map_natCast]))⟩
  obtain rfl : ι = algebraMap ℚ F := Subsingleton.elim ..
  have ok : Polynomial.aeval x L.d ≠ 0 := by
    have := A.eval_isUnit p.val
    rw [p.prop] at this
    exact this.ne_zero
  let y : TracePt L := { Ω := F, x := x, ok := ok }
  obtain ⟨g⟩ := K.nonempty y
  obtain ⟨i,rfl⟩ := (t.atPath g).surjective p
  have he : (fun j => Cover.pullFiber (f j) (t.atPath g i)) =
      t.atPath g ∘ (i * ·) := funext fun j => Subtype.ext (hf j y g i)
  rw [he]
  exact (t.atPath g).bijective.comp (Equiv.mulLeft i).bijective

end MeasureET.TraceKit.SheetTrace

namespace MumfordTate.B

open L MeasureET Matrix Arith.Local

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
variable {C : Core T F} {ρ : GQ →* GL T ZHat}
variable (R : TraceRep C ρ) (p : ℕ) [Fact p.Prime] (m j : ℕ)

namespace Service

abbrev I := ↥(joint R p m j).range

instance finite : Finite (I R p m j) := by
  have := (R.finite_root (p^j)).1
  unfold I
  infer_instance

lemma size : Nat.card (I R p m j) ≤ p ^ (rate T F * m + 2*j) := by
  have := (R.finite_root (p^j)).1
  obtain ⟨u⟩ := R.hasRoot (p^j)
  choose rep hr using fun x : I R p m j => x.property
  let enc (s : R.Γ) :
      ((F ⊕ T) → (F ⊕ T) → ZMod (p^m)) × (R.Root (p^j)) × ZMod (p^j) :=
    ⟨(R.rhoMod (p^m) s).val, R.rootAct (p^j) s u, PadicInt.toZModPow j (cycQ p (R.gal s)).val⟩
  have hi : Injective (enc ∘ rep) := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    apply Subtype.ext
    rw [← hr x, ← hr y]
    exact Prod.ext (Units.ext h₁) (R.rootAct_ext p C.pos.ne' u h₂ h₃)
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := F ⊕ T)]
  rw [Nat.card_zmod, Nat.card_zmod, ← pow_mul, ← pow_mul, rate, mul_comm _ m,
    two_mul j, pow_add, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (R.finite_root _).2)

def act : R.Γ →* Equiv.Perm (I R p m j) :=
  (MulAction.toPermHom (I R p m j) (I R p m j)).comp (joint R p m j).rangeRestrict

lemma locally : IsLocallyConstant (act R p m j) := by
  have h : IsLocallyConstant (joint R p m j) :=
    (R.locallyConstant_rhoMod _).prodMk (R.locallyConstant_rootAct _)
  have h' : IsLocallyConstant (joint R p m j).rangeRestrict := by
    rw [IsLocallyConstant.iff_exists_open] at *
    intro x
    obtain ⟨U,hU,hx,he⟩ := h x
    exact ⟨U,hU,hx,fun y hy => Subtype.ext (he y hy)⟩
  exact h'.comp (MulAction.toPermHom _ _)

lemma factors {q : ℕ} (hq : q.Coprime p) :
    R.FactorsAway q (act R p m j) := by
  refine ⟨p^m,inferInstance,p^j,inferInstance,hq.pow_right _,hq.pow_right _,
    fun s hs ht _ => ?_⟩
  rw [act, MonoidHom.comp_apply, show (joint R p m j).rangeRestrict s = 1 from
    Subtype.ext (Prod.ext hs ht), map_one]

variable (w : F ⊕ T → ZMod (p^m))

def label (x : I R p m j) := x.val.1.val *ᵥ w

lemma labels : R.Labels (p^m) (act R p m j) (label R p m j w) := by
  intro s x
  rw [label, label, mulVec_mulVec]
  rfl

lemma act_one (s) :
    act R p m j s 1 = (joint R p m j).rangeRestrict s :=
  mul_one _

variable {R p m j w}
variable (P : R.PacketCover (p^m) (act R p m j) (label R p m j w))

def mk : Stamp R p m j P.A where
  route g := P.trace.atPath g 1
  changePt _ _ _ := P.trace.changePt ..
  onto {y} x := by
    obtain ⟨g⟩ := R.nonempty y
    obtain ⟨i,rfl⟩ := (P.trace.atPath g).surjective x
    obtain ⟨s, rfl⟩ := (joint R p m j).rangeRestrict_surjective i
    exact ⟨R.pre g s, by beta_reduce; rw [P.trace.pre, act_one]⟩
  eq g s t := by
    rw [P.trace.pre, P.trace.pre, Equiv.apply_eq_iff_eq, act_one, act_one]
    exact Subtype.ext_iff
  regular := P.trace.regular (fun s i => by rw [act_one]; rfl)
  size := P.trace.card.trans_le (size ..)

lemma orbit (s) :
    (mk P).orbit s = P.trace.baseC (act R p m j s 1) :=
  P.trace.pre ..

lemma postmark : (mk P).Postmark P.mark w where
  label s := by
    rw [orbit, P.label_sheet, act_one]
    rfl
  mon {q s a} ha := by
    obtain ⟨i,rfl⟩ := P.trace.baseC.surjective a
    rw [orbit] at ha
    rw [P.mon q _ _ ha, orbit, map_mul]
    rfl

lemma receipt {D : Address R p} (h : P.Agrees D.ev D.decays D.read) :
    (mk P).Receipt P.mark D w where
  decays := h.good
  read r g := by
    have := h.eq r g 1
    rw [show label R p m j w 1 = w from one_mulVec w] at this
    exact this

end Service

open Service in
public theorem ServiceTheorem.assemblyStep : ServiceTheorem := by
  intro T F _ _ _ _ C ρ R p hp D h
  obtain ⟨s,hs,hP⟩ := h
  refine ⟨insert p (Subtype.val '' sᶜ), ((Filter.mem_cofinite.mp hs).image _).insert _,
    fun m j w => ?_⟩
  obtain ⟨P,h,g⟩ := hP m _ _ _ (locally R p m j) (labels R p m j w)
  exact ⟨P.A,P.mark,mk P,postmark P,receipt P h,
    fun q hq => g q (by_contra fun hf => hq (Or.inr ⟨q,hf,rfl⟩))
      (factors R p m j ((Nat.coprime_primes q.2 hp.out).mpr (fun he => hq (Or.inl he))))⟩

end MumfordTate.B
end OAI.NumberTheory.Transcendence

module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Core

/-! Tower maps. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

/-- A map is safe if it is induced locally on bars. No fixed lag is
assumed here. -/
def Safe (T S : Tower M) (f : T → S) : Prop :=
  ∀ a, ∀ᶠ c in atBot, ∀ d, ∀ᶠ b in atTop,
    ∃ g : T.bar a b ⟶ₒ S.bar c d, ∀ x : T.suf a,
      ∃ h, g (T.see a b x) = S.see c d ⟨f x,h⟩

structure Hom (T S : Tower M) where
  toAdd : T →+ S
  rolls (s) (x) : toAdd (T.roll s x) = S.roll s (toAdd x)
  safe : Safe T S toAdd

infixr:25 " ⟶ₜ " => OAI.NumberTheory.ShaFiniteness.Tower.Hom

variable {R : Tower M}

namespace Safe

/-- Quick constructor when bars are aligned. -/
theorem aligned {f : T → S} (h : ∀ a b,
    ∃ g : T.bar a b ⟶ₒ S.bar a b, ∀ x : T.suf a,
      ∃ h, g (T.see a b x) = S.see a b ⟨f x,h⟩) : Safe T S f := by
  intro a
  filter_upwards [eventually_le_atBot a] with c hc d
  filter_upwards [eventually_ge_atTop d] with b hb
  obtain ⟨g,hg⟩ := h a b
  refine ⟨(S.trim hc hb).comp g, fun x => ?_⟩
  obtain ⟨k,e⟩ := hg x
  exact ⟨S.anti hc k, by rw [Obj.Hom.comp_apply,e,trim_see]⟩


theorem comp {f g} (hg : Safe S R g) (hf : Safe T S f) :
    Safe T R (fun x => g (f x)) := by
  intro a
  obtain ⟨a',ha⟩ := (hf a).exists
  filter_upwards [hg a'] with c hc d
  obtain ⟨b',G,hG⟩ := (hc d).exists
  filter_upwards [ha b'] with b hb
  obtain ⟨F,hF⟩ := hb
  refine ⟨G.comp F, fun x => ?_⟩
  obtain ⟨hy,e⟩ := hF x
  simpa only [Obj.Hom.comp_apply, e] using hG ⟨_,hy⟩

theorem zero : Safe T S (fun _ => 0) := aligned fun a b =>
  ⟨0, fun _ => ⟨(S.suf a).zero_mem, (map_zero (S.see a b)).symm⟩⟩

theorem sub {f g} (hf : Safe T S f) (hg : Safe T S g) :
    Safe T S (fun x => f x - g x) := by
  intro a
  filter_upwards [hf a,hg a] with c u v d
  filter_upwards [u d,v d] with b u v
  obtain ⟨F,hF⟩ := u
  obtain ⟨G,hG⟩ := v
  refine ⟨F-G, fun x => ?_⟩
  obtain ⟨hy,e⟩ := hF x
  obtain ⟨hz,e'⟩ := hG x
  refine ⟨(S.suf _).sub_mem hy hz, ?_⟩
  rw [Obj.Hom.sub_apply,e,e',← map_sub]; rfl

end Safe

namespace Hom

instance : FunLike (T ⟶ₜ S) T S := ⟨fun f => f.toAdd, by
  rintro ⟨u,_⟩ ⟨v,_⟩ h
  cases DFunLike.coe_injective (F := T →+ S) h
  rfl⟩

instance : AddMonoidHomClass (T ⟶ₜ S) T S where
  map_zero f := map_zero f.toAdd
  map_add f := map_add f.toAdd

@[ext] theorem ext {f g : T ⟶ₜ S} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem toAdd_apply (f : T ⟶ₜ S) (x : T) : f.toAdd x = f x := rfl

@[simp] theorem map_roll (f : T ⟶ₜ S) (s) (x : T) :
    f (T.roll s x) = S.roll s (f x) := f.rolls ..

instance : Zero (T ⟶ₜ S) := ⟨⟨0, by simp, Safe.zero⟩⟩
instance : Sub (T ⟶ₜ S) := ⟨fun f g => ⟨f.toAdd - g.toAdd, by simp, f.safe.sub g.safe⟩⟩
instance : Neg (T ⟶ₜ S) := ⟨fun f => ⟨-f.toAdd, by simp, by
  change Safe T S (fun x => -f.toAdd x)
  simpa only [zero_sub] using Safe.zero.sub f.safe⟩⟩
instance : Add (T ⟶ₜ S) := ⟨fun f g => ⟨f.toAdd + g.toAdd, by simp, by
  change Safe T S (fun x => f.toAdd x + g.toAdd x)
  simpa only [zero_sub,sub_neg_eq_add] using f.safe.sub (Safe.zero.sub g.safe)⟩⟩
@[simp] theorem zero_apply (x : T) : (0 : T ⟶ₜ S) x = 0 := rfl
@[simp] theorem add_apply (f g : T ⟶ₜ S) (x : T) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : T ⟶ₜ S) (x : T) : (-f) x = -(f x) := rfl
@[simp] theorem sub_apply (f g : T ⟶ₜ S) (x : T) : (f - g) x = f x - g x := rfl

instance : AddCommGroup (T ⟶ₜ S) where
  add_assoc f g h := ext fun x => add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x => zero_add (f x)
  add_zero f := ext fun x => add_zero (f x)
  add_comm f g := ext fun x => add_comm (f x) (g x)
  neg_add_cancel f := ext fun x => neg_add_cancel (f x)
  sub_eq_add_neg f g := ext fun x => sub_eq_add_neg (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → T ⟶ₜ S) (x : T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun g : T ⟶ₜ S => g x, rfl⟩, fun _ _ => rfl⟩ : (T ⟶ₜ S) →+ S) f s


def comp (g : S ⟶ₜ R) (f : T ⟶ₜ S) : T ⟶ₜ R :=
  ⟨g.toAdd.comp f.toAdd, by simp, g.safe.comp f.safe⟩

@[simp] theorem comp_apply (g : S ⟶ₜ R) (f : T ⟶ₜ S) (x : T) :
    g.comp f x = g (f x) := rfl

end Hom

def id (T : Tower M) : T ⟶ₜ T :=
  ⟨AddMonoidHom.id T, fun _ _ => rfl,
    Safe.aligned (fun _ _ => ⟨Obj.id _, fun x => ⟨x.property, rfl⟩⟩)⟩

@[simp] theorem id_apply (x : T) : T.id x = x := rfl

end OAI.NumberTheory.ShaFiniteness.Tower

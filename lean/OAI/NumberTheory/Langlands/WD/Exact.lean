module

public import OAI.NumberTheory.Langlands.WD.Subobject
public import OAI.NumberTheory.Langlands.WD.Restrict
public import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Exact functors and splittings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {A B C A' B' C' : WD k W} (D : WD k W)
  {i : A.Hom B} {p : B.Hom C}
  (f : W' →* W) (hf : Compatible f)
  (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) (a : kˣ) (n : ℤ)

namespace ShortExact

variable (h : ShortExact i p)
include h

theorem comp : ShortExact (i.restrict f hf) (p.restrict f hf) :=
  .of_r (h.r.comp f)

theorem twistChar : ShortExact (i.twistChar χ hχ) (p.twistChar χ hχ) :=
  .of_r (h.r.twist χ)

theorem unram : ShortExact (i.unram a) (p.unram a) := h.twistChar ..

theorem tate : ShortExact (i.tate n) (p.tate n) := h.unram ..

theorem dual : ShortExact p.dualMap i.dualMap := .of_r h.r.dual

theorem prod {i' : A'.Hom B'} {p' : B'.Hom C'} (h' : ShortExact i' p') :
    ShortExact (i.prodMap i') (p.prodMap p') :=
  .of_r (h.r.prod h'.r)

theorem lTensor :
    ShortExact ((Hom.id D).tensorMap i) ((Hom.id D).tensorMap p) :=
  .of_r (h.r.lTensor D.r)

theorem rTensor :
    ShortExact (i.tensorMap (Hom.id D)) (p.tensorMap (Hom.id D)) :=
  .of_r (h.r.rTensor D.r)

end ShortExact

namespace SES

theorem comp : A.SES B C → (A.comp f hf).SES (B.comp f hf) (C.comp f hf)
  | ⟨_, _, h⟩ => (h.comp f hf).ses

theorem twistChar : A.SES B C →
    (A.twistChar χ hχ).SES (B.twistChar χ hχ) (C.twistChar χ hχ)
  | ⟨_, _, h⟩ => (h.twistChar χ hχ).ses

theorem unram : A.SES B C → (A.unram a).SES (B.unram a) (C.unram a) := twistChar _ _

theorem tate : A.SES B C → (A.tate n).SES (B.tate n) (C.tate n) := unram _

theorem dual : A.SES B C → C.dual.SES B.dual A.dual
  | ⟨_, _, h⟩ => h.dual.ses

theorem prod : A.SES B C → A'.SES B' C' → (A.prod A').SES (B.prod B') (C.prod C')
  | ⟨_, _, h⟩, ⟨_, _, h'⟩ => (h.prod h').ses

theorem lTensor : A.SES B C → (D.tensor A).SES (D.tensor B) (D.tensor C)
  | ⟨_, _, h⟩ => (h.lTensor D).ses

theorem rTensor : A.SES B C → (A.tensor D).SES (B.tensor D) (C.tensor D)
  | ⟨_, _, h⟩ => (h.rTensor D).ses

end SES

/-! ### Splittings -/

theorem shortExact_prod (A B : WD k W) : ShortExact (A.inl B) (A.snd B) :=
  .of_r (FRep.shortExact_prod A.r B.r)

theorem ses_prod (A B : WD k W) : A.SES (A.prod B) B :=
  (shortExact_prod A B).ses

namespace ShortExact

variable (h : ShortExact i p)
include h

theorem iso_of_section (s : C.Hom B) (hs : ∀ z, p (s z) = z) : B.Iso (A.prod C) := by
  symm
  apply (i.coprod s).iso
  apply Hom.bijective_of_surjective
  · intro y
    have h0 : p (y - s (p y)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨x, hx⟩ := (h.exact _).mp h0
    exact ⟨(x, p y), (congrArg (· + s (p y)) hx).trans (sub_add_cancel ..)⟩
  · simp [h.ses.dim]

theorem iso_of_retraction (r : B.Hom A) (hr : ∀ x, r (i x) = x) : B.Iso (A.prod C) := by
  apply (r.prod p).iso
  apply Hom.bijective_of_injective
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := (h.exact _).mp (show p y = 0 from congrArg Prod.snd hy)
    have hx : r (i x) = 0 := congrArg Prod.fst hy
    rw [hr] at hx
    rw [hx, map_zero]
  · simp [h.ses.dim]

variable {D}

theorem factor_left (f : D.Hom B) (hf : ∀ x, p (f x) = 0) :
    ∃ g : D.Hom A, ∀ x, i (g x) = f x := by
  let e := i.equivRange h.injective
  let f' := f.codRestrict i.stable_range fun x => (h.exact _).mp (hf x)
  refine ⟨e.symm.toHom.comp f', fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f' x))

theorem factor_right (f : B.Hom D) (hf : ∀ x, f (i x) = 0) :
    ∃ g : C.Hom D, ∀ x, g (p x) = f x := by
  let e := p.quotEquiv i.stable_range h.ker h.surjective
  let f' := f.liftQ i.stable_range (by rintro _ ⟨x, rfl⟩; exact hf x)
  refine ⟨f'.comp e.symm.toHom, fun x => ?_⟩
  exact congrArg f' (e.symm_apply_apply (B.mkQ _ i.stable_range x))

theorem unique_left (hn : Subsingleton (D.Hom A))
    {f g : D.Hom B} (he : ∀ x, p (f x) = p (g x)) : f = g := by
  obtain ⟨k, hk⟩ := h.factor_left (f - g) fun x => by
    rw [Hom.sub_apply, map_sub, he, sub_self]
  rw [Subsingleton.elim k 0] at hk
  exact sub_eq_zero.mp (Hom.ext fun x => (hk x).symm.trans (map_zero i))

end ShortExact

end OAI.NumberTheory.Langlands.WD

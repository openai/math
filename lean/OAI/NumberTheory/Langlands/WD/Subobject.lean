module

public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.WD.Morphism
public import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# More on subobjects
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open Langlands

open Langlands.WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B C : WD k W)

open Function

@[simp] theorem stable_bot : A.Stable ⊥ := by
  rintro x (hx : x = 0)
  rw [hx, map_zero]
  rfl

@[simp] theorem stable_top : A.Stable ⊤ := fun _ _ => trivial

section

variable {A B} {S T : A.r.Subrep}

theorem Stable.inf (hs : A.Stable S) (ht : A.Stable T) : A.Stable (S ⊓ T) :=
  fun _ h => ⟨hs h.1, ht h.2⟩

theorem Stable.sup (hs : A.Stable S) (ht : A.Stable T) : A.Stable (S ⊔ T) := by
  intro x hx
  rw [Subrepresentation.mem_sup] at *
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact ⟨_, hs hy, _, ht hz, (map_add A.N y z).symm⟩

theorem Stable.map (h : A.Stable S) (f : A.Hom B) : B.Stable (S.map f.r) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, h hx, f.map_N x⟩

theorem Stable.comap (h : A.Stable S) (f : B.Hom A) : B.Stable (S.comap f.r) := by
  intro x hx
  change f (B.N x) ∈ S
  rw [f.map_N]
  exact h hx

end

section

variable (S : A.r.Subrep) (hs : A.Stable S)

theorem subtype_injective : Injective (A.subtype S hs) := Subtype.val_injective

@[simp] theorem subtype_apply (x : A.sub S hs) : A.subtype S hs x = x.val := rfl

@[simp] theorem range_subtype : (A.subtype S hs).r.range = S := A.r.range_subtype S

theorem mkQ_surjective : Surjective (A.mkQ S hs) := A.r.mkQ_surjective S

@[simp] theorem ker_mkQ : (A.mkQ S hs).r.ker = S := A.r.ker_mkQ S

@[simp] theorem mkQ_eq_zero {x : A} : A.mkQ S hs x = 0 ↔ x ∈ S := A.r.mkQ_eq_zero S

end

namespace Hom

variable {A B} (f : A.Hom B)

theorem stable_ker : A.Stable f.r.ker := by
  intro x hx
  change f _ = 0
  rw [map_N, show f x = 0 from hx, map_zero]

theorem stable_range : B.Stable f.r.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, f.map_N x⟩

variable {S : A.r.Subrep} {T : B.r.Subrep} (hs : A.Stable S) (ht : B.Stable T)

def codRestrict (h : ∀ x, f x ∈ T) : A.Hom (B.sub T ht) :=
  ⟨f.r.codRestrict T h, fun x => Subtype.ext (f.map_N x)⟩

@[simp] theorem codRestrict_val (h) (x : A) : (f.codRestrict ht h x).val = f x := rfl

def mapSub (h : S ≤ T.comap f.r) : (A.sub S hs).Hom (B.sub T ht) :=
  ⟨f.r.mapSub S T h, fun x => Subtype.ext (f.map_N x.val)⟩

@[simp] theorem mapSub_val (h) (x : A.sub S hs) : (f.mapSub hs ht h x).val = f x.val := rfl

def rangeRestrict : A.Hom (B.sub f.r.range f.stable_range) :=
  f.codRestrict _ fun x => ⟨x, rfl⟩

@[simp] theorem rangeRestrict_val (x : A) : (f.rangeRestrict x).val = f x := rfl

theorem rangeRestrict_surjective : Surjective f.rangeRestrict := f.r.rangeRestrict_surjective

def liftQ (h : S ≤ f.r.ker) : (A.quot S hs).Hom B :=
  ⟨f.r.liftQ S h, by
    intro x
    obtain ⟨x, rfl⟩ := A.mkQ_surjective S hs x
    exact f.map_N x⟩

@[simp] theorem liftQ_mk (h) (x : A) : f.liftQ hs h (A.mkQ S hs x) = f x := rfl

def mapQ (h : S ≤ T.comap f.r) : (A.quot S hs).Hom (B.quot T ht) :=
  ⟨f.r.mapQ S T h, by
    intro x
    obtain ⟨x, rfl⟩ := A.mkQ_surjective S hs x
    exact congrArg (B.mkQ T ht) (f.map_N x)⟩

@[simp] theorem mapQ_mk (h) (x : A) :
    f.mapQ hs ht h (A.mkQ S hs x) = B.mkQ T ht (f x) := rfl

def equivRange (hf : Injective f) : A.Equiv (B.sub f.r.range f.stable_range) :=
  ⟨f.r.equivRange hf, f.rangeRestrict.map_N⟩

def quotEquiv (hk : f.r.ker = S) (hf : Surjective f) : (A.quot S hs).Equiv B :=
  ⟨f.r.quotEquiv S hk hf, (f.liftQ hs hk.ge).map_N⟩

end Hom

/-! ### Short exact sequences -/

variable {A B C} {i : A.Hom B} {p : B.Hom C}

theorem ShortExact.ses (h : ShortExact i p) : A.SES B C := ⟨_, _, h⟩

theorem ShortExact.of_r (h : FRep.ShortExact i.r p.r) : ShortExact i p :=
  ⟨h.injective, h.surjective, h.exact⟩

theorem ShortExact.ker (h : ShortExact i p) : p.r.ker = i.r.range := h.r.ker

theorem ShortExact.zero (h : ShortExact i p) (x : A) : p (i x) = 0 := h.r.zero x

theorem ShortExact.of_dim (hi : Injective i) (hp : Surjective p) (h0 : ∀ x, p (i x) = 0)
    (hd : B.r.dim = A.r.dim + C.r.dim) : ShortExact i p :=
  .of_r (.of_dim hi hp h0 hd)

theorem Hom.shortExact_ker (p : B.Hom C) (hp : Surjective p) :
    ShortExact (B.subtype p.r.ker p.stable_ker) p :=
  .of_r (p.r.shortExact_ker hp)

theorem Hom.shortExact_range (i : A.Hom B) (hi : Injective i) :
    ShortExact i (B.mkQ i.r.range i.stable_range) :=
  .of_r (i.r.shortExact_range hi)

theorem ses_sub_quot (A : WD k W) (S : A.r.Subrep) (hs : A.Stable S) :
    (A.sub S hs).SES A (A.quot S hs) :=
  (A.shortExact_quot S hs).ses

theorem SES.exists_sub : A.SES B C →
    ∃ (S : B.r.Subrep) (hs : B.Stable S), A.Iso (B.sub S hs) ∧ (B.quot S hs).Iso C
  | ⟨i, p, h⟩ => ⟨_, i.stable_range, (i.equivRange h.injective).iso,
    (p.quotEquiv i.stable_range h.ker h.surjective).iso⟩

theorem SES.dim (h : A.SES B C) : B.r.dim = A.r.dim + C.r.dim := h.r.dim

theorem SES.congr {A' B' C' : WD k W} (h : A.SES B C)
    (a : A.Iso A') (b : B.Iso B') (c : C.Iso C') : A'.SES B' C' := by
  have hd : B'.r.dim = A'.r.dim + C'.r.dim := by
    rw [← a.r.dim, ← b.r.dim, ← c.r.dim, h.dim]
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨i, p, h⟩ := h
  refine ⟨a.homCongr b i, b.homCongr c p, .of_dim
    (b.injective.comp (h.injective.comp a.symm.injective))
    (c.surjective.comp (h.surjective.comp b.symm.surjective)) ?_ hd⟩
  intro x
  rw [Equiv.homCongr_apply, Equiv.homCongr_apply, b.symm_apply_apply, h.zero, map_zero]

end OAI.NumberTheory.Langlands.WD

module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-!
# Quotients of abelian sheaves

`AbSh.quot`: quotient by an open subgroup in stalks. Special case:
cokernel.

As for modules (`ModSh.Sub.quotient`), use the general `Sheets.quotient`;
so we have definitional compatibility on stalks.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {S T : Site}

namespace AbSh

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

section

variable (A) (P : A.Subgroups)
variable (h : A.IsOpenSub P)

include h in
lemma open_mkQ : A.sheets.KernelPairOpen (fun p => QuotientAddGroup.mk' (P p)) := by
  intro _ _ _ hs ht _ x e
  obtain ⟨_, y, i, rfl, hy⟩ := h (hs.sub ht) x (QuotientAddGroup.eq_iff_sub_mem.mp e)
  exact ⟨_, y, i, rfl, fun q z => QuotientAddGroup.eq_iff_sub_mem.mpr (hy q z)⟩

def quotSheets : Sheets (fun p => (A.stalk p) ⧸ (P p)) :=
  A.sheets.quotient _ (open_mkQ A P h) (fun p => QuotientAddGroup.mk'_surjective (P p))

/-- Quotient by an open subgroup family. -/
abbrev quot : AbSh S where
  stalk p := AddCommGrpCat.of ((A.stalk p) ⧸ (P p))
  sheets := A.quotSheets P h
  additive := Sheets.Map.additive_of_surjective (fun p => QuotientAddGroup.mk' (P p))
    (Sheets.map_quotient ..) (fun p => QuotientAddGroup.mk'_surjective (P p))

def mkQ : A.Hom (A.quot P h) :=
  ⟨fun p => QuotientAddGroup.mk' (P p), Sheets.map_quotient ..⟩

lemma mkQ_surjective (p : S.pt) : Function.Surjective ((A.mkQ P h).app p) :=
  QuotientAddGroup.mk'_surjective (P p)

@[simp] lemma mkQ_eq_zero (p : S.pt) (x) :
    (A.mkQ P h).app p x = 0 ↔ x ∈ P p :=
  QuotientAddGroup.eq_zero_iff x

lemma mkQ_exact (p) : Function.Exact ((A.subtype P h).app p) ((A.mkQ P h).app p) :=
  fun _ => (mkQ_eq_zero ..).trans
    ⟨fun hx => ⟨⟨_, hx⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

end

section

variable {P : A.Subgroups} {E : AbSh T}

def Hom.liftQ (f : A.Hom B) (h : A.IsOpenSub P)
    (hf : ∀ p, P p ≤ (f.app p).ker) : (A.quot P h).Hom B where
  app p := QuotientAddGroup.lift (P p) (f.app p) (hf p)
  map := (A.mkQ P h).map.of_surjective (A.mkQ_surjective P h) f.map

lemma Hom.liftQ_mkQ (f : A.Hom B) (h : A.IsOpenSub P) (hf) :
    (f.liftQ h hf).comp (A.mkQ P h) = f := rfl

@[implicit_reducible]
def Arrow.liftQ (f : A.Arrow E) (h : A.IsOpenSub P)
    (hf : ∀ p, P (f.base p) ≤ (f.app p).ker) :
    (A.quot P h).Arrow E where
  base := f.base
  app p := QuotientAddGroup.lift _ _ (hf p)
  map := (f.base.pull_map (A.mkQ P h).map).of_surjective
    (fun p => A.mkQ_surjective _ _ (f.base p)) f.map

lemma Arrow.liftQ_mkQ (f : A.Arrow E) (h : A.IsOpenSub P) (hf) :
    (f.liftQ h hf).comp (A.mkQ P h).arrow = f :=
  Arrow.ext (Geom.id_comp _) fun _ => .refl _

def Hom.mapQuot (f : A.Hom B) {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P p, f.app p x ∈ Q p) :
    (A.quot P h).Hom (B.quot Q k) :=
  ((B.mkQ Q k).comp f).liftQ h fun p _ hx => (mkQ_eq_zero ..).mpr (hf p _ hx)

lemma Hom.mapQuot_mkQ (f : A.Hom B) {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q) (hf) :
    (f.mapQuot h k hf).comp (A.mkQ P h) = (B.mkQ Q k).comp f := rfl

@[implicit_reducible]
def Arrow.mapQuot (f : A.Arrow E) {Q : E.Subgroups}
    (h : A.IsOpenSub P) (k : E.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.quot P h).Arrow (E.quot Q k) :=
  (Arrow.ofHom f.base ((E.mkQ Q k).comp f.hom)).liftQ h
    (fun p _ hx => (mkQ_eq_zero ..).mpr (hf p _ hx))

lemma Arrow.mapQuot_mkQ (f : A.Arrow E) {Q : E.Subgroups}
    (h : A.IsOpenSub P) (k : E.IsOpenSub Q) (hf) :
    (f.mapQuot h k hf).comp (A.mkQ P h).arrow = (E.mkQ Q k).arrow.comp f :=
  Arrow.ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm) fun _ => .refl _

end

namespace Hom

theorem cancel_surjective (f : A.Hom B) (hf : ∀ p, Function.Surjective (f.app p))
    {g k : B.Hom C} (h : g.comp f = k.comp f) : g = k := by
  ext p x
  obtain ⟨x, rfl⟩ := hf p x
  exact congrArg (fun u => Hom.app u p x) h

theorem arrow_cancel_surjective (f : A.Hom B) (hf : ∀ p, Function.Surjective (f.app p))
    {E : AbSh T} {g k : B.Arrow E} (h : g.comp f.arrow = k.comp f.arrow) : g = k := by
  have hb := congrArg Arrow.base h
  change (Geom.id _).comp _ = (Geom.id _).comp _ at hb
  rw [Geom.id_comp, Geom.id_comp] at hb
  rcases g with ⟨_, g, _⟩
  rcases k with ⟨_, k, _⟩
  cases hb
  congr
  ext p x
  obtain ⟨x, rfl⟩ := hf _ x
  exact DFunLike.congr_fun (congrFun (eq_of_heq (Arrow.mk.inj h).2) p) x

variable (f : A.Hom B)

abbrev range : AbSh S :=
  B.sub (fun p => (f.app p).range) f.map.open_range

lemma range_open : B.IsOpenSub (fun p => (f.app p).range) :=
  f.map.open_range

def toRange : A.Hom f.range :=
  f.liftSub f.range_open fun _ x => ⟨x, rfl⟩

def rangeι : f.range.Hom B :=
  B.subtype _ f.range_open

lemma toRange_surjective (p : S.pt) : Function.Surjective (f.toRange.app p) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

lemma rangeι_injective (p : S.pt) : Function.Injective (f.rangeι.app p) :=
  Subtype.val_injective

@[simp] lemma rangeι_toRange : f.rangeι.comp f.toRange = f := rfl

abbrev cokernel : AbSh S :=
  B.quot (fun p => (f.app p).range) f.map.open_range

def cokernelπ : B.Hom f.cokernel :=
  B.mkQ _ f.map.open_range

lemma cokernelπ_exact (p) : Function.Exact (f.app p) (f.cokernelπ.app p) :=
  fun x => mkQ_eq_zero _ _ _ p x

lemma cokernelπ_surjective (p) : Function.Surjective (f.cokernelπ.app p) :=
  mkQ_surjective _ _ _ p

@[simp] lemma cokernelπ_comp : f.cokernelπ.comp f = 0 := by
  ext p x
  exact (f.cokernelπ_exact p _).mpr ⟨x, rfl⟩

lemma cokernel_ext {g k : f.cokernel.Hom C} (h : g.comp f.cokernelπ = k.comp f.cokernelπ) :
    g = k := cancel_surjective _ f.cokernelπ_surjective h

def cokernelDesc (g : B.Hom C) (h : g.comp f = 0) : f.cokernel.Hom C :=
  g.liftQ _ fun p _ ⟨x, e⟩ =>
    (congrArg (g.app p) e.symm).trans (congrArg (fun u => Hom.app u p x) h)

@[simp] lemma cokernelDesc_π (g : B.Hom C) (h) : (f.cokernelDesc g h).comp f.cokernelπ = g := rfl

def cokernelMap (g : C.Hom D) (s : A.Hom C) (t : B.Hom D)
    (h : g.comp s = t.comp f) : f.cokernel.Hom g.cokernel :=
  f.cokernelDesc (g.cokernelπ.comp t) (by
    rw [comp_assoc, ← h, ← comp_assoc, cokernelπ_comp]; rfl)

lemma cokernelMap_π (g : C.Hom D) (s : A.Hom C) (t : B.Hom D) (h) :
    (f.cokernelMap g s t h).comp f.cokernelπ = g.cokernelπ.comp t := rfl

end Hom

end AbSh

namespace Geom

lemma pullAb_sub (f : Geom T S) (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) :
    f.pullAb (A.sub P h) = (f.pullAb A).sub _ (h.pull f) := by
  unfold pullAb AbSh.sub
  congr 1
  exact h.pull_sub f

lemma pullAb_quot (f : Geom T S) (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) :
    f.pullAb (A.quot P h) = (f.pullAb A).quot _ (h.pull f) := by
  unfold pullAb AbSh.quot
  congr 1
  exact (Sheets.quotient_eq_of_map _ _ (f.pull_map (A.mkQ P h).map)).symm

end Geom

end OAI.NumberTheory.Transcendence

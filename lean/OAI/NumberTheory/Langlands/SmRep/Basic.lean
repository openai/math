module

public import OAI.NumberTheory.Langlands.SmRep.Hom
public import OAI.NumberTheory.Langlands.SmRep.Sub
public import OAI.NumberTheory.Langlands.SmRep.Constructions

/-!
# Kernels and images
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

namespace Sub

def comap (T : σ.Sub) (f : π.Hom σ) : π.Sub where
  toSubmodule := T.toSubmodule.comap f.toLinearMap
  stable g x h := by
    change f _ ∈ T
    rw [f.comm]
    exact T.stable g h

@[simp] lemma mem_comap (T : σ.Sub) (f : π.Hom σ) (x : π) :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

def map (S : π.Sub) (f : π.Hom σ) : σ.Sub where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  stable := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨π.ρ g x, S.stable g hx, f.comm g x⟩

lemma mem_map {S : π.Sub} {f : π.Hom σ} {y : σ} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

lemma map_le_iff_le_comap {S : π.Sub} {T : σ.Sub} {f : π.Hom σ} :
    S.map f ≤ T ↔ S ≤ T.comap f :=
  Submodule.map_le_iff_le_comap

lemma gc_map_comap (f : π.Hom σ) :
    GaloisConnection (fun S => map S f) (fun T => comap T f) :=
  fun _ _ => map_le_iff_le_comap

end Sub

namespace Hom

def ker (f : π.Hom σ) : π.Sub := (⊥ : σ.Sub).comap f

@[simp] lemma mem_ker (f : π.Hom σ) (x : π) :
    x ∈ f.ker ↔ f x = 0 := Iff.rfl

def range (f : π.Hom σ) : σ.Sub where
  toSubmodule := LinearMap.range f.toLinearMap
  stable := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_, f.comm g x⟩

lemma mem_range (f : π.Hom σ) (y : σ) :
    y ∈ f.range ↔ ∃ x, f x = y := Iff.rfl

lemma mem_range_self (f : π.Hom σ) (x : π) : f x ∈ f.range := ⟨x,rfl⟩

lemma range_le {f : π.Hom σ} {S : σ.Sub} :
    f.range ≤ S ↔ ∀ x, f x ∈ S :=
  ⟨fun h x => h ⟨x,rfl⟩, by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma ker_eq_bot (f : π.Hom σ) : f.ker = ⊥ ↔ Function.Injective f := by
  rw [← Sub.toSubmodule_injective.eq_iff]
  exact LinearMap.ker_eq_bot

lemma range_eq_top (f : π.Hom σ) : f.range = ⊤ ↔ Function.Surjective f := f.range.eq_top_iff

@[simp] lemma range_eq_bot (f : π.Hom σ) : f.range = ⊥ ↔ f = 0 := by
  rw [← le_bot_iff, range_le]
  exact ⟨fun h => Hom.ext (fun x => h x), fun h x => h ▸ (⊥ : σ.Sub).zero_mem⟩

@[simp] lemma ker_eq_top (f : π.Hom σ) : f.ker = ⊤ ↔ f = 0 := by
  rw [Sub.eq_top_iff]
  exact ⟨fun h => Hom.ext (fun x => h x), fun h x => h ▸ rfl⟩

def codRestrict (f : π.Hom σ) (T : σ.Sub) (h : ∀ x, f x ∈ T) :
    π.Hom (σ.sub T) :=
  ⟨f.toLinearMap.codRestrict T.toSubmodule h, fun g x => Subtype.ext (f.comm g x)⟩

@[simp] lemma incl_codRestrict (f : π.Hom σ) (T : σ.Sub) (h) (x : π) :
    T.incl (f.codRestrict T h x) = f x := rfl

def liftQ (f : π.Hom σ) (S : π.Sub) (h : S ≤ f.ker) :
    (π.quot S).Hom σ :=
  ⟨S.toSubmodule.liftQ f.toLinearMap h, by
    intro g x
    obtain ⟨x,rfl⟩ := S.ses.surjective x
    exact f.comm g x⟩

@[simp] lemma liftQ_proj (f : π.Hom σ) (S : π.Sub) (h) (x : π) :
    f.liftQ S h (S.proj x) = f x := rfl

def rangeRestrict (f : π.Hom σ) : π.Hom (σ.sub f.range) :=
  f.codRestrict f.range f.mem_range_self

@[simp] lemma incl_rangeRestrict (f : π.Hom σ) (x : π) :
    f.range.incl (f.rangeRestrict x) = f x := rfl

lemma rangeRestrict_surjective (f : π.Hom σ) : Function.Surjective f.rangeRestrict := by
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

def isoRange (f : π.Hom σ) (h : Function.Injective f) :
    π.Iso (σ.sub f.range) :=
  f.rangeRestrict.ofBijective ⟨fun _ _ h' => h (congrArg f.range.incl h'), f.rangeRestrict_surjective⟩

def isoQuot (f : π.Hom σ) (h : Function.Surjective f) :
    (π.quot f.ker).Iso σ :=
  (f.liftQ _ le_rfl).ofBijective (by
    constructor
    · rw [← ker_eq_bot, ← le_bot_iff]
      intro x hx
      obtain ⟨x,rfl⟩ := f.ker.ses.surjective x
      exact (f.ker.ses.exact x).mpr ⟨⟨x,hx⟩,rfl⟩
    · intro y
      obtain ⟨x,rfl⟩ := h y
      exact ⟨f.ker.proj x,rfl⟩)

@[simp] lemma isoQuot_proj (f : π.Hom σ) (h) (x : π) :
    f.isoQuot h (f.ker.proj x) = f x := rfl

lemma ses_of_surjective (f : π.Hom σ) (h : Function.Surjective f) :
    SES f.ker.incl f where
  injective := f.ker.ses.injective
  exact y := ⟨fun h => ⟨⟨y,h⟩,rfl⟩, by rintro ⟨⟨x,hx⟩,rfl⟩; exact hx⟩
  surjective := h

end Hom

lemma Sub.proj_eq_zero (S : π.Sub) (x : π) : S.proj x = 0 ↔ x ∈ S :=
  Submodule.Quotient.mk_eq_zero _

lemma Hom.ses_of_injective (f : π.Hom σ) (h : Function.Injective f) :
    SES f f.range.proj where
  injective := h
  exact := f.range.proj_eq_zero
  surjective := f.range.ses.surjective

lemma Sub.incl_mem (S : π.Sub) (x : π.sub S) : S.incl x ∈ S := x.property

lemma Sub.mem_iff (S : π.Sub) (x : π) : x ∈ S ↔ ∃ y, S.incl y = x :=
  ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩

lemma SES.range_eq_ker {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) :
    f.range = g.ker :=
  Sub.ext fun _ => (h.exact _).symm

lemma SES.comp_apply {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g) (x : π) :
    g (f x) = 0 := (h.exact _).mpr ⟨x,rfl⟩

namespace Iso

def subEquiv (e : π.Iso σ) : π.Sub ≃o σ.Sub where
  toFun S := S.comap e.symm.toHom
  invFun S := S.comap e.toHom
  left_inv S := by ext; simp
  right_inv S := by ext; simp
  map_rel_iff' := by
    intro S T
    change S.comap e.symm.toHom ≤ T.comap e.symm.toHom ↔ _
    simp only [Sub.le_def, Sub.mem_comap, coe_toHom]
    constructor
    · intro h x
      obtain ⟨y,rfl⟩ := e.symm.surjective x
      exact fun a => h a
    · intro h x a
      exact h a

end Iso
end OAI.NumberTheory.Langlands.SmRep

module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil

/-! # Maps into bounded pieces -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {u v w : List (Step n E)} {S T : Space k} {a b c : ℕ}

namespace bounded

variable (p k σ w a) in
abbrev ι : bounded p k σ w a ⟶ marked p k σ w := (marked.piece p k σ w a).ι

lemma ι_mapsBounded : marked.MapsBounded (ι p k σ w a) a := fun _ x => x.property

lemma hom_ext {f g : T ⟶ bounded p k σ w a} (h : f ≫ ι .. = g ≫ ι ..) : f = g :=
  Space.hom_ext fun _ x => Subtype.ext (congrArg (fun f => Hom.app f x) h)

def lift {f : T ⟶ marked p k σ w} (h : marked.MapsBounded f a) :
    T ⟶ bounded p k σ w a :=
  (marked.piece p k σ w a).lift f (fun x => h x)

@[reassoc (attr := simp)]
lemma lift_ι {f : T ⟶ marked p k σ w} (h : marked.MapsBounded f a) :
    lift h ≫ ι .. = f := rfl

end bounded

namespace J

variable {i j : J p k n σ}

def Allows (j : J p k n σ) (a b : ℕ) : Prop :=
  ∃ d : ℕ, j.gauge.Bounded d ∧ a + d ≤ b

lemma Allows.le : Allows j a b → a ≤ b :=
  fun ⟨_,_,h⟩ => (Nat.le_add_right ..).trans h

lemma Allows.mono (h : Allows j a b) (le : b ≤ c) : Allows j a c :=
  let ⟨d,h₁,h₂⟩ := h
  ⟨d,h₁,h₂.trans le⟩

lemma Allows.inv (h : Allows j a b) : Allows j⁻¹ a b :=
  let ⟨d,h₁,h₂⟩ := h
  ⟨d,by simpa using h₁.inv,h₂⟩

lemma Allows.mul (h : Allows i b c) (h' : Allows j a b) : Allows (i*j) a c :=
  let ⟨d,h₁,h₂⟩ := h
  let ⟨e,h₃,h₄⟩ := h'
  ⟨d+e,by simpa using h₁.mul h₃,by omega⟩

lemma allows_one (h : a ≤ b) : Allows (1 : J p k n σ) a b := ⟨0,by simp,h⟩

lemma exists_allows [Finite E] (j : J p k n σ) (a : ℕ) : ∃ b, Allows j a b :=
  let ⟨d,h⟩ := j.gauge.exists_bounded
  ⟨a+d.toNat,d.toNat,h.weaken (by omega),le_rfl⟩

end J

namespace marked.MapsBounded

variable {f : T ⟶ marked p k σ w}

lemma mono (h : MapsBounded f a) (le : a ≤ b) : MapsBounded f b :=
  fun _ x => piece_mono le (h x)

lemma comp (h : MapsBounded f a) (g : S ⟶ T) : MapsBounded (g ≫ f) a :=
  fun _ x => h (g.app x)

lemma translate [Finite E] {j : J p k n σ} (h : MapsBounded f a) (hj : j.Allows a b) :
    MapsBounded (f ≫ marked.translate j w) b :=
  let ⟨_,hd,le⟩ := hj
  fun A x => ((Within.map (h x) (latSpace.shrinkHom_translate j)).trans
    (latSpace.within_translate j A hd)).mono le

end marked.MapsBounded

namespace bounded

variable (p k σ w)

def expand (h : a ≤ b) : bounded p k σ w a ⟶ bounded p k σ w b :=
  lift (ι_mapsBounded.mono h)

@[reassoc (attr := simp)]
lemma expand_ι (h : a ≤ b) : expand p k σ w h ≫ ι .. = ι .. := rfl

@[simp] lemma expand_refl : expand p k σ w (le_refl a) = 𝟙 _ := rfl

@[reassoc (attr := simp)]
lemma expand_expand (h : a ≤ b) (g : b ≤ c) :
    expand p k σ w h ≫ expand _ _ _ _ g = expand _ _ _ _ (h.trans g) := rfl

variable {p k σ} [Finite E] {i j : J p k n σ}

def translate (h : j.Allows a b) : bounded p k σ w a ⟶ bounded p k σ w b :=
  lift (ι_mapsBounded.translate h)

@[reassoc (attr := simp)]
lemma translate_ι (h : j.Allows a b) :
    translate w h ≫ ι .. = ι .. ≫ marked.translate j w := rfl

lemma translate_one (h : (1 : J p k n σ).Allows a b) :
    translate w h = expand p k σ w h.le :=
  hom_ext (by rw [translate_ι, marked.translate_one, Category.comp_id, expand_ι])

@[reassoc]
lemma translate_translate (h : i.Allows a b) (g : j.Allows b c) :
    translate w h ≫ translate w g = translate w (g.mul h) :=
  hom_ext (by simp [marked.translate_mul])

end bounded
end OAI.NumberTheory.Langlands.LatticeModifications

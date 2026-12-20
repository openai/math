module

public import OAI.NumberTheory.RankCircuits.Frost.Shade
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.PowerTag
public import OAI.NumberTheory.RankCircuits.W.Tag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open NumberField Spectrum Square

variable [PrismAPI] [IsGalois ℚ K]

def entry (n : ℕ) (s : Stamp) (σ : Gal(K/ℚ)) : Entry K :=
  ⟨σ,s.toBand,s.m n⟩

variable (P)

/-- Integral tag marking at one stamp and color. -/
def hue (n : ℕ) (s : Stamp) (σ : Gal(K/ℚ)) : Dye P where
  check x f := x.Tagged (entry n s σ) f
  sub hf hg v F j hj := (hf v F j hj).sub (hg v F j hj)
  carry h c v F j hj :=
    (c v).tag (F.slab_cell j) ⟨j.a,j.b,subset_rfl⟩ (h v F j hj)
  vanish h := h.powerTag
  zero := Sharp.PowerTag.const _ _
  mul hc :=
    ⟨fun h v F j hj => (World.tag_mul_cancel hc _ _).mp (h v F j hj),
     fun h v F j hj => (World.tag_mul_cancel hc _ _).mpr (h v F j hj)⟩

lemma hue_mono (n : ℕ) {s t : Stamp} (h : t ≤ s) (σ : Gal(K/ℚ)) :
    (hue P n s σ).shade.toMark.Stronger (hue P n t σ).shade.toMark := by
  have le : t.m n ≤ s.m n :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left h.2 (by positivity))
  rintro α x f ⟨d,g,c,hg⟩
  exact ⟨_,_,c,fun v F j hj =>
    Ideal.pow_le_pow_right le (hg v F j (hj.trans_superset h.1))⟩

/-- Wire of colored channels. -/
abbrev SpectrumWire (K L : Type) [Field K] [NumberField K] := Gal(K/ℚ) → L → K

variable {P} {L : Type}

/-- Mark a tuple by coordinate shades. -/
def palette (shades : Gal(K/ℚ) → L → Shade P) :
    Mark P (SpectrumWire K L) :=
  Mark.all fun σ => Mark.all fun i =>
    (shades σ i).toMark.pull {
      toFun v := v σ i
      map_zero' := rfl
      map_add' _ _ := rfl }

variable (P) in
def crayon (L : Type) (n : ℕ) (s : Stamp) :
    Mark P (SpectrumWire K L) :=
  palette fun σ _ => (hue P n s σ).shade

lemma crayon_mono (n : ℕ) {s t : Stamp} (h : t ≤ s) :
    (crayon P L n s).Stronger (crayon P L n t) :=
  fun h' σ i => hue_mono P n h σ (h' σ i)

def spray : (L → 𝓞 K) →+ SpectrumWire K L where
  toFun v _ i := v i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma spray_iff (n : ℕ) (s : Stamp) (x : Desk P α) (f : α → L → 𝓞 K) :
    (crayon P L n s).check x (spray ∘ f) ↔
    ∀ σ i, x.Tagged (entry n s σ) (fun a => f a i) :=
  forall_congr' fun σ => forall_congr' fun _ => (hue P n s σ).shade_iff _

variable [Fintype L]

def act (A : Gal(K/ℚ) → Matrix L L K) :
    SpectrumWire K L →+ SpectrumWire K L where
  toFun v σ := (A σ).mulVec (v σ)
  map_zero' := funext fun _ => Matrix.mulVec_zero _
  map_add' _ _ := funext fun _ => Matrix.mulVec_add ..

def maskMap (A : Gal(K/ℚ) → Matrix L L K) :
    (L → 𝓞 K) × (L → 𝓞 K) →+ SpectrumWire K L :=
  spray.comp (.snd ..) - (act A).comp (spray.comp (.fst ..))

variable (P) in
def dyeMask (n : ℕ) (s : Stamp) (A : Gal(K/ℚ) → Matrix L L K) :
    Mark P ((L → 𝓞 K) × (L → 𝓞 K)) :=
  (crayon P L n s).pull (maskMap A)

omit [PrismAPI] [IsGalois ℚ K] in
lemma act_palette {shades : Gal(K/ℚ) → L → Shade P}
    {A : Gal(K/ℚ) → Matrix L L K}
    (ha : ∀ σ i j, A σ i j ≠ 0 → shades σ i = shades σ j) :
    (palette shades).Stronger ((palette shades).pull (act A)) := by
  intro α x f h σ i
  change (shades σ i).check x (fun a => ∑ j, A σ i j * f a σ j)
  rw [show (fun a => ∑ j, A σ i j * f a σ j) =
      ∑ j, fun a => A σ i j * f a σ j by ext; simp]
  apply Mark.sum
  intro j
  by_cases ne : A σ i j = 0
  · simp only [ne,zero_mul]; exact (shades σ i).zero
  rw [ha σ i j ne]
  exact (shades σ j).smul (h σ j) _

lemma act_crayon (A : Gal(K/ℚ) → Matrix L L K) (n : ℕ) (s : Stamp) :
    (crayon P L n s).Stronger ((crayon P L n s).pull (act A)) :=
  act_palette fun _ _ _ _ => rfl

variable {A : Gal(K/ℚ) → Matrix L L K} {n : ℕ} {s : Stamp} {x : Desk P α}

lemma dyeMask_vanish {u v : α → L → 𝓞 K} (h : x.Vanish u) :
    (dyeMask P n s A).check x (fun a => (u a, v a)) ↔
    ∀ σ i, x.Tagged (entry n s σ) (fun a => v a i) := by
  let m := crayon P L n s
  rw [← spray_iff]
  let f := act A ∘ spray ∘ u
  change m.check x ((spray ∘ v) - f) ↔ m.check x (spray ∘ v)
  have hf : m.check x f := m.vanish ((h.comp _).comp _)
  exact ⟨fun hg => by simpa using m.add hg hf, fun hg => m.sub hg hf⟩

end OAI.NumberTheory.RankCircuits.Frost

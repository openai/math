module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface
public import OAI.NumberTheory.Langlands.UFrame.Sky

/-! # Physical Rain

Ambient contrapositive data for the lantern argument. `Audible` is the
interface on the pressure book that we use; informally it allows us to
pass to finer ultrafilters with a fixed scanner on each fiber which
realizes one failure of a pressure bound while respecting every success.
We bake in exhaustion and booking invariance of that scanner.

The view of `rain` is always in physical units. `β` converts page units
to physical units. `H` is the testing cap in page units.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

def Chime {v : Venue l y} {Z : Finset ℕ} {T : Type*}
    (f : v.Pose Z → T) : Prop :=
  (∀ x j, f (x.remark j) = f x) ∧
  ∀ x y, y.offset = x.offset →
    (∀ k, (y.pair k).string = (x.pair k).string) →
    (∀ k, l.geometry.Blur (x.label k) (y.label k)) → f y = f x

lemma Chime.comp {v : Venue l y} {Z : Finset ℕ} {T T' : Type*}
    {f : v.Pose Z → T} (h : Chime f) (g : T → T') :
    Chime (g ∘ f) :=
  ⟨fun x j => congrArg g (h.1 x j),fun x y a b c => congrArg g (h.2 x y a b c)⟩

variable {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges}
  {w : Arrays S a.slots} {H : ℝ} {β : I → ℝ}

structure Skyfall (r : Station I l y) (U : UFrame I) (a : Badges)
    (w : Arrays S a.slots) (β : I → ℝ) (H : ℝ) where
  rain : ∀ i, r.poses a i → ℝ
  width_pos (i) : 0 < β i
  height_pos : 0 < H
  nonneg : ∀ᶠ i in U.f, ∀ x, 0 ≤ rain i x
  chime : ∀ᶠ i in U.f, Chime (rain i)
  weather (B : ℝ) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ P ∈ Set.Icc 0 (B * (β i * H)),
      Nonempty (Forecast (r.v i) a.slots (rain i) (r.AllowsMark a n i)
        w (β i * H) P ε n)

namespace Skyfall

variable (s : Skyfall r U a w β H)

def High (set : Set (Σ i, r.poses a i)) (d : ℝ) :=
  ∀ b < d, ∀ᶠ i in U.f, ∀ x, ⟨i,x⟩ ∈ set → β i * b ≤ s.rain i x

def Thick (β : I → ℝ) (U : UFrame I) :=
  ∃ b > 0, ∀ᶠ i in U.f, b ≤ β i

lemma thick_lim {L} (h : Tendsto β U.f (𝓝 L)) (hL : 0 < L) :
    Thick β U :=
  ⟨_,half_pos hL,h.eventually (le_mem_nhds (half_lt_self hL))⟩

lemma thick_top (h : Tendsto β U.f atTop) : Thick β U :=
  ⟨1,one_pos,h.eventually (eventually_ge_atTop _)⟩

lemma forecast (hw : Thick β U) {P} (hp : 0 ≤ P) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, Nonempty (Forecast (r.v i) a.slots (s.rain i) (r.AllowsMark a n i)
      w (β i * H) P ε n) := by
  obtain ⟨b,hb,hh⟩ := hw
  have hH := s.height_pos
  filter_upwards [s.weather (P/(b*H)) n ε he, hh] with i hi h
  apply hi P
  refine ⟨hp,?_⟩
  calc
    P = P/(b*H) * (b*H) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

end Skyfall

variable {A : Type*} [Preorder A] {E : Surface (U.Sky (r.poses a)) A}

def Audible (r : Station I l y) (U : UFrame I) (a : Badges)
    (w : Arrays S a.slots) (β : I → ℝ)
    (E : Surface (U.Sky (r.poses a)) A) :=
  ∀ (m : A) (H : ℝ), 0 < H →
  ∀ (X : I → Type) (site : ∀ i, X i → r.poses a i) (d : ℝ), d ≤ H →
  ¬ E.Covers m (U.sees {p | p.2 ∈ Set.range (site p.1)}) (fun _ => d) →
    ∃ (J : Type u) (V : UFrame J) (f : J → I), Tendsto f V.f U.f ∧
    ∃ s : Skyfall (r.reindex f) V a w (β ∘ f) H,
      (∀ set c, c ≤ H → E.Covers m (U.sees set) (fun _ => c) →
        s.High {p | ⟨f p.1,p.2⟩ ∈ set} c) ∧
      ∃ b < d, ∃ x : ∀ j, X (f j),
        ∀ᶠ j in V.f, s.rain j (site _ (x j)) ≤ β (f j) * b

lemma refine_exists {X : I → Type} {p : ∀ i, X i → Prop}
    (h : ∀ᶠ i in U.f, ∃ x, p i x) :
    ∃ (J : Type u) (V : UFrame J) (f : J → I), Tendsto f V.f U.f ∧
      ∃ x : ∀ j, X (f j), ∀ j, p _ (x j) := by
  classical
  let J := {i // ∃ x, p i x}
  obtain ⟨i,hi⟩ := h.exists
  let g (i' : I) : J := if h : ∃ x, p i' x then ⟨i', h⟩ else ⟨i,hi⟩
  refine ⟨J, ⟨U.ultra.map g⟩, Subtype.val, ?_, fun j => j.property.choose,
    fun j => j.property.choose_spec⟩
  intro s hs
  change ∀ᶠ i in U.f, (g i).val ∈ s
  filter_upwards [h, hs] with i hi hs
  simpa [g, hi]

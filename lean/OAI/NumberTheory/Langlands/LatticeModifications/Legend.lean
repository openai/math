module

public import OAI.NumberTheory.Langlands.LatticeModifications.Province

/-!
# Legend for a region

Joint version of a province, for a fixed set of active slots and
quake shapes. There are no chamber hypotheses at this level; honesty
requires that widths bold in every slot are wide in the orchard.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Pillar Supply Filter
open scoped Topology

namespace Supply.Face

def focus (f : Face) (j : ℕ) : (f → ℝ) →ₗ[ℝ] (f → ℝ) :=
  LinearMap.pi fun i => if i.val.1 = j then LinearMap.proj i else 0

lemma focus_apply (f : Face) (j : ℕ) (x : f → ℝ) (i : f) :
    f.focus j x i = if i.val.1 = j then x i else 0 := by
  simp only [focus, LinearMap.pi_apply]
  split <;> rfl

end Supply.Face

def Badges.dyes (A : Badges) (f : Face) : f → ℝ := fun i => A.width i

lemma Badges.dyes_slot (A : Badges) (f : Face) (j : ℕ) :
    (A.atSlot j).dyes f = f.focus j (A.dyes f) := by
  ext i
  simp only [Face.focus_apply, dyes, width]
  by_cases h : i.val.1 = j
  · rw [ite_eq_left h]
    congr 1
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro b hb hb'
    refine ite_eq_right fun e => hb' ?_
    exact mem_atSlot.mpr ⟨hb, by simpa [Badge.slot, e]⟩
  · rw [ite_eq_right h, Finset.sum_eq_zero, Rat.cast_zero]
    rintro b hb
    refine ite_eq_right fun e => h ?_
    rw [← e]
    exact (mem_atSlot.mp hb).2


variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

abbrev FieldSetup.Tints (S : FieldSetup F) (Z : Finset ℕ) :=
  Z → S.clock.Pigment → ℝ

def FieldSetup.Bold (S : FieldSetup F) (p : Nat.Primes) (y : ℕ → S.QuakeShape)
    {Z} (u : S.Tints Z) : Prop :=
  ∀ j : Z, S.clock.Bold p (y j).order (u j)

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain

def wash (t : Terrain l y) (Z : Finset ℕ) (f : Face) :
    (f → ℝ) →ₗ[ℝ] S.Tints Z :=
  LinearMap.pi fun j => (t.sched.paint f).comp (f.focus j)

def inks (t : Terrain l y) (Z : Finset ℕ) (A : Badges) : S.Tints Z :=
  fun j => t.sched.pigment (A.atSlot j)

variable {Z : Finset ℕ} {f : Face} {t : Terrain l y} {A : Badges}

lemma wash_dyes (t : Terrain l y) (Z : Finset ℕ) (e : A.face ⊆ f) :
    t.wash Z f (A.dyes f) = t.inks Z A := by
  funext j
  change t.sched.paint f (f.focus j _) = _
  rw [← Badges.dyes_slot]
  exact t.sched.paint_width ((Finset.image_mono _ (Finset.filter_subset ..)).trans e)

lemma Legal.bold (m : Legal f t) {x : f → ℝ} (h : ∀ j ∈ Z, 0 < f.focus j x) :
    S.Bold p y (t.wash Z f x) := by
  intro j
  apply ClockData.bold_tint _ _ _ _ (h j j.property)
  intro i pos
  rw [Face.focus_apply] at pos
  split at pos
  · rename_i h
    rw [← h]
    exact m.chamber i i.property
  · exact False.elim (lt_irrefl _ pos)

lemma Legal.inks (m : Legal f t) (e : A.face ⊆ f) (hz : Z ⊆ A.slots) :
    S.Bold p y (t.inks Z A) := by
  intro j
  have s : t.sched.Strict p (fun i => (y i).order) (A.atSlot j) :=
    fun _ hb => m.chamber _ (e (Finset.mem_image_of_mem _ (Badges.mem_atSlot.mp hb).1))
  apply s.bold
  obtain ⟨b,hb,hj⟩ := Finset.mem_image.mp (hz j.property)
  ext i
  rw [Finset.mem_singleton, Badges.slots, Finset.mem_image]
  exact ⟨by rintro ⟨_, hh, rfl⟩; exact (Badges.mem_atSlot.mp hh).2,
    by rintro rfl; exact ⟨b,Badges.mem_atSlot.mpr ⟨hb,hj⟩,hj⟩⟩

variable {I : Type} {U : UFrame I} {T : I → Terrain l y}

lemma Climate.wash (m : Climate U f T t) {X : I → f → ℝ} {x}
    (hx : Tendsto X U.f (𝓝 x)) (Z : Finset ℕ) :
    Tendsto (fun i => (T i).wash Z f (X i)) U.f (𝓝 (t.wash Z f x)) := by
  refine tendsto_pi_nhds.mpr fun j => m.paint ?_
  exact (((f.focus j).continuous_of_finiteDimensional.tendsto _).comp hx)

end Terrain

structure Legend (l : S.Scope p) (y : ℕ → S.QuakeShape) (Z : Finset ℕ) (σ : Type) where
  O : Orchard σ
  mix : S.Tints Z →ₗ[ℝ] (σ → ℝ)
  loc {v : Venue l y} {Z'} : v.Pose Z' → O.S

variable {Z : Finset ℕ} {σ : Type} {t : Terrain l y} {f : Face} {A : Badges}

namespace Legend
variable (L : Legend l y Z σ)

structure Honest : Prop where
  sound : L.O.Sound
  tucked : L.O.Tucked
  free : L.O.Free
  no_credit : ¬L.O.credit
  dim : L.O.dim = S.clock.totalDim * Z.card
  gross u : L.O.gross (L.mix u) = ∏ j : Z, S.clock.lenRR 0 (S.clock.bleed (u j))
  wide {u} : S.Bold p y u → L.O.wide (L.mix u)

/-- Weak classes identify the two sides in ordinary slots. This is
separate as it is not needed for unary provincial income. -/
def Calm : Prop :=
  ∀ u, (∀ j : Z, u j = 0 ∨ ((y j).Ordinary ∧ S.clock.bleed (u j) = 0)) →
    L.O.weak (L.mix u) 0

lemma continuous_mix : Continuous L.mix :=
  L.mix.continuous_of_finiteDimensional

def paint (t : Terrain l y) (f : Face) : (f → ℝ) →ₗ[ℝ] σ → ℝ :=
  L.mix.comp (t.wash Z f)

def width (t : Terrain l y) (A : Badges) : σ → ℝ :=
  L.mix (t.inks Z A)

lemma paint_width (t : Terrain l y) (e : A.face ⊆ f) :
    L.paint t f (A.dyes f) = L.width t A := by
  simp [paint, t.wash_dyes _ e, width]

lemma climate_paint {I : Type} {U : UFrame I} {T : I → Terrain l y}
    (m : Terrain.Climate U f T t)
    {X : I → f → ℝ} {x} (hx : Tendsto X U.f (𝓝 x)) :
    Tendsto (fun i => L.paint (T i) f (X i)) U.f (𝓝 (L.paint t f x)) :=
  (L.continuous_mix.tendsto _).comp (m.wash hx Z)

lemma climate_width {I : Type} {U : UFrame I} {T : I → Terrain l y}
    (m : Terrain.Climate U f T t) (e : A.face ⊆ f) :
    Tendsto (fun i => L.width (T i) A) U.f (𝓝 (L.width t A)) := by
  simp only [← L.paint_width _ e]
  exact L.climate_paint m tendsto_const_nhds

namespace Honest

variable {L} (h : L.Honest)
include h

lemma paint (m : Terrain.Legal f t)
    {x} (hx : ∀ j ∈ Z, 0 < f.focus j x) :
    L.O.wide (L.paint t f x) :=
  h.wide (m.bold hx)

lemma width (m : Terrain.Legal f t) (e : A.face ⊆ f) (hz : A.slots = Z) :
    L.O.wide (L.width t A) :=
  h.wide (m.inks e hz.ge)

lemma harvest (t : Terrain l y) (hz : A.slots = Z) :
    L.O.gross (L.width t A) = t.sched.harvest A := by
  rw [Legend.width, h.gross, Schedule.harvest, hz, ← Z.prod_attach]
  refine Finset.prod_congr (by ext; simp) (fun j _ => ?_)
  rw [Schedule.yield_pigment]
  rfl

end Honest
end Legend

namespace Province

def legend (P : Province l) (y : ℕ → S.QuakeShape) (j : ℕ) :
    Legend l y {j} S.clock.Pigment where
  O := P.O
  mix := LinearMap.proj ⟨j, Finset.mem_singleton_self _⟩
  loc := P.loc j

variable {P : Province l} {j : ℕ}

lemma Honest.legend (h : P.Honest) {q : l.Quake} (hq : P.inside q)
    (hy : q.shape = y j) : (P.legend y j).Honest where
  sound := h.sound
  tucked := h.tucked
  free := h.free
  no_credit := h.no_credit
  dim := by simpa [Province.legend] using h.dim
  gross u := by
    rw [Fintype.prod_eq_single ⟨j, Finset.mem_singleton_self _⟩]
    · exact h.gross _
    · exact fun i hi => False.elim (hi (Subtype.ext (Finset.mem_singleton.mp i.2)))
  wide w := h.wide hq (hy.symm ▸ w ⟨j, Finset.mem_singleton_self _⟩)

lemma width (P : Province l) (t : Terrain l y) (hz : A.slots = {j}) :
    (P.legend y j).width t A = t.sched.pigment A := by
  have e : A.atSlot j = A := Finset.filter_true_of_mem (by
    intro b hb
    have : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    rwa [hz] at this)
  change t.sched.pigment (A.atSlot j) = _
  rw [e]

end Province
end OAI.NumberTheory.Langlands.LatticeModifications

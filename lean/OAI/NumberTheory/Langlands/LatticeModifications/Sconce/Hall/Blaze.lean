module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Garland
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Splitting a unary hall for the charge auction

Docks are the individual badges where extra workers will be issued.
Wage width on each is its available width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall

structure Blaze (h : Hall u l) where
  P : Reserve
  Q : Reserve
  W : Reserve
  union : P = W ⊔ Q
  apart (b n) : W b n = true → Q b n = false
  fire : ∃ b ∈ h.A, 0 < WorkerSet.width (W b)

namespace Blaze

open FieldSetup
variable {h : Hall u l} (x : h.Blaze)

def docks := h.A.filter fun b => 0 < WorkerSet.width (x.W b)

lemma mem_docks {b} : b ∈ x.docks ↔ b ∈ h.A ∧ 0 < WorkerSet.width (x.W b) :=
  Finset.mem_filter

abbrev Dock := ↥x.docks

lemma mem (b : x.Dock) : b.val ∈ h.A := (x.mem_docks.mp b.property).1

lemma here (b : x.Dock) : b.val.slot = h.j := h.here (x.mem b)

lemma empty {b} (hb : b ∈ h.A) (e : b ∉ x.docks) : x.W b = ⊥ := by
  funext n
  change x.W b n = false
  exact Bool.eq_false_iff.mpr fun h' =>
    e (x.mem_docks.mpr ⟨hb, WorkerSet.width_pos.mpr ⟨n,h'⟩⟩)

lemma nonempty : x.docks.Nonempty :=
  let ⟨b,hb,p⟩ := x.fire
  ⟨b,x.mem_docks.mpr ⟨hb,p⟩⟩

abbrev ss := x.docks.image fun b => h.r.s0.side b.col

def G : Garland (h.y h.j) x.ss x.Dock where
  side b := ⟨_,Finset.mem_image_of_mem _ b.property⟩
  color b := h.r.s0.color b.val.col

lemma good : x.G.Good p where
  onto s :=
    let ⟨b,hb,e⟩ := Finset.mem_image.mp s.property
    ⟨⟨b,hb⟩,Subtype.ext e⟩
  ordered b := by
    have h' := h.valid.strict _ (x.mem b)
    rw [x.here] at h'
    exact h'
  cap_ok := l.cap_ok

def width (b : x.Dock) : ℝ :=
  (h.r.x b.val).width * WorkerSet.width (x.W b)

lemma width_pos (b : x.Dock) : 0 < x.width b :=
  mul_pos (by positivity) (x.mem_docks.mp b.property).2

lemma dab :
    h.r.s0.dab h.r.x x.W h.A =
      ∑ b : x.Dock, x.width b • S.clock.ink (x.G.side b) (x.G.color b) := by
  rw [Schedule.dab, ← Finset.sum_subset (s₁ := x.docks)]
  · rw [← Finset.sum_attach]; rfl
  · exact Finset.filter_subset ..
  · intro b hb e
    rw [x.empty hb e, WorkerSet.width_bot, mul_zero, zero_smul]

end Blaze
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce

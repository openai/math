module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Placed

/-!
# Moving to safe poses
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open Pairing HeckeLFunctions Align

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level} {H : Harmonic L.ground.K} {n : ℕ} {ι J : Type}
local notation "K" => (L.groundKit H)
local notation "Chart" => Kit.A K (Kit.ord K n)

structure Rack (L : T.Level) (H : Harmonic L.ground.K) (n : ℕ) (ι J : Type) where
  back : Back L ι
  pose : ι → (L.groundKit H).Pose n
  pick : J → ι

namespace Rack
variable (r : Rack L H n ι J)

/-- Realizing a background element on normalized poses. -/
def Shows (y : ι → (K).R) (a : Chart) : Prop :=
  ∀ i, (K).eval ((K).ord n) (r.pose i) a = y i

/-- Reading only safe poses. -/
def pricing : Chart →ₐ[B.k] (J → (K).R) :=
  AlgHom.pi fun j => (K).eval ((K).ord n) (r.pose (r.pick j))

/-- Cash: restriction of background to safe poses. -/
def cash (X : L.Spool) : Submonoid (Op J X) where
  carrier := {y | ∃ x ∈ r.back.alg X, x ∘ r.pick = y}
  one_mem' := ⟨1, one_mem _, rfl⟩
  mul_mem' := by rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩; exact ⟨_, mul_mem hx hy,rfl⟩

variable {P : Type}
variable [L.CoreScores] [L.Running]

def desk (sell : (J → (K).R) → P → Prop) : Desk L ι J K ((K).ord n) P where
  back := r.back
  pose := r.pose
  pick := r.pick
  m := {
    cash := r.cash
    placed X := Set.ofPred X.Placed
    shown := Set.range r.pricing
    sale := sell }

/-- Seeding on normalized pose grid. -/
structure Seeded : Prop where
  back : r.back.Valid
  injective : Function.Injective r.pricing
  separated {X : L.Spool} {x f} {a : Chart} :
    x ∈ r.back.alg X → X.Placed f → r.pricing a = onOp f (x ∘ r.pick) →
    r.Shows (onOp f x) a
  seed {X : L.Spool} : X.Pos → ∀ s : Set (Op ι X), s ⊆ r.back.alg X →
    (∀ x ∈ s, ∀ y ∈ s, Commute x y) →
    ∃ f, X.Placed f ∧ ∀ x ∈ s, ∃ a, r.Shows (onOp f x) a

namespace Seeded
variable {r} (h : r.Seeded) {X : L.Spool}
include h

lemma place (hx : X.Pos) : ∃ f, X.Placed f := by
  obtain ⟨f,hf,-⟩ := h.seed hx ∅ (Set.empty_subset _) (by simp)
  exact ⟨f,hf⟩

lemma inj (hx : X.Pos) {x y} (hs : x ∈ r.back.alg X) (ht : y ∈ r.back.alg X)
    (he : x ∘ r.pick = y ∘ r.pick) : x = y := by
  obtain ⟨f,hf⟩ := h.place hx
  have eo : (x-y) ∘ r.pick = 0 := show x ∘ r.pick - y ∘ r.pick = 0 from sub_eq_zero.mpr he
  have es := h.separated (a := 0) (sub_mem hs ht) hf (by rw [eo,map_zero,map_zero])
  apply sub_eq_zero.mp
  funext i
  apply hf.injective
  simpa only [map_zero,Pi.zero_apply] using! (es i).symm

lemma display (hx : X.Pos) (s : Set (Op J X)) (hc : s ⊆ r.cash X)
    (hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b) :
    ∃ f, X.Placed f ∧ Set.MapsTo (onOp f) s (Set.range r.pricing) := by
  let t : Set (Op ι X) := {x | x ∈ r.back.alg X ∧ x ∘ r.pick ∈ s}
  have ht : ∀ x ∈ t, ∀ y ∈ t, Commute x y := fun x ha y hb =>
    h.inj hx (mul_mem ha.1 hb.1) (mul_mem hb.1 ha.1) (hs _ ha.2 _ hb.2)

  obtain ⟨f,hf,hr⟩ := h.seed hx t (fun _ ha => ha.1) ht
  refine ⟨f,hf,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hc hy
  obtain ⟨a,ha⟩ := hr x ⟨hx,hy⟩
  exact ⟨a, funext fun j => ha (r.pick j)⟩

lemma ready [AddCommMonoid P] [LE P] (sell : (J → (K).R) → P → Prop)
    (hz : ∀ a, sell (r.pricing a) 0)
    (hm : ∀ {x y p q}, sell x p → sell y q → sell (x*y) (p+q))
    (hl : ∀ {x p q}, sell x p → q ≤ p → sell x q) :
    (r.desk sell).Ready where
  back := h.back
  market := {
    cashWr := by rintro X Y _ ⟨x,hx,rfl⟩; exact ⟨_,h.back.wr hx Y,rfl⟩
    cashWl := by rintro X Y _ ⟨x,hx,rfl⟩; exact ⟨_,h.back.wl hx X,rfl⟩
    placedWr hy hf := Spool.Placed.wr hf hy
    placedWl hx hf := Spool.Placed.wl hf hx
    one := (map_one r.pricing ▸ hz 1 : sell 1 0)
    shownSale := by rintro _ ⟨a,rfl⟩; exact hz a
    mul := hm
    mono := hl
    display := h.display }
  cash hx := ⟨_,hx,rfl⟩
  reflects := by rintro X f _ hf x hx ⟨a,he⟩; exact ⟨a,funext (h.separated hx hf he)⟩
  inj _ _ he := h.injective (funext fun j => congrFun he (r.pick j))

end Seeded
end Rack
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Magnified lattice limits

No bound on rescaled total ranks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology

/-- Pin one ultrafilter; termwise realization arguments will need no larger universes. -/
abbrev late : Filter ℕ := UFrame.omega.f

structure Zoom where
  /-- Rank multiplier. -/
  m : ℕ → ℝ
  mn : ∀ᶠ i in late, 0 ≤ m i

namespace Zoom
variable (z : Zoom)

def Null (a : ℕ → ℝ) : Prop := Tendsto (fun i => z.m i * a i) late (𝓝 0)

lemma null (a : ℕ → ℝ) (h : ∀ᶠ i in late, a i = 0) : z.Null a :=
  tendsto_const_nhds.congr' (h.mono fun _ e => (mul_eq_zero_of_right _ e).symm)

variable {z}

lemma Null.add {a b} (ha : z.Null a) (hb : z.Null b) :
    z.Null (fun i => a i + b i) := by
  simpa only [Null, mul_add, add_zero] using Tendsto.add ha hb

lemma Null.mono {a b} (ha : z.Null a) (hb : ∀ᶠ i in late, 0 ≤ b i ∧ b i ≤ a i) :
    z.Null b := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
  · exact (z.mn.and hb).mono fun _ h => mul_nonneg h.1 h.2.1
  · exact (z.mn.and hb).mono fun _ h => mul_le_mul_of_nonneg_left h.2.2 h.1

variable (z) (L : ℕ → Type) [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]

def setoid : Setoid (∀ i, L i) where
  r x y := z.Null (fun i => rdist (x i) (y i))
  iseqv.refl _ := z.null _ (Eventually.of_forall fun _ => rdist_self _)
  iseqv.symm h := h.mono (Eventually.of_forall fun _ => ⟨rdist_nonneg ..,(rdist_comm ..).le⟩)
  iseqv.trans h k := (h.add k).mono
    (Eventually.of_forall fun _ => ⟨rdist_nonneg ..,rdist_triangle ..⟩)

/-- Unbounded total lattice. -/
def View := Quotient (z.setoid L)

variable {L}

lemma compat {x y u v} (h : (z.setoid L).r x y) (k : (z.setoid L).r u v) :
    (z.setoid L).r (x ⊔ u) (y ⊔ v) ∧ (z.setoid L).r (x ⊓ u) (y ⊓ v) :=
  ⟨(Null.add h k).mono (Eventually.of_forall fun _ => ⟨rdist_nonneg ..,
      (le_add_of_nonneg_right (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)⟩),
    (Null.add h k).mono (Eventually.of_forall fun _ => ⟨rdist_nonneg ..,
      (le_add_of_nonneg_left (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)⟩)⟩

/-- A raw sequence interpreted in the zoom. -/
def see : (∀ i, L i) → z.View L := Quotient.mk _

lemma exists_rep : Function.Surjective (z.see (L:=L)) := Quotient.mk_surjective

section
local instance : Max (z.View L) :=
  ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ k => (z.compat h k).1⟩
local instance : Min (z.View L) :=
  ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ k => (z.compat h k).2⟩

instance : Lattice (z.View L) := fast_instance% Lattice.mk'
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg z.see (sup_comm a b))
  (fun x y w => Quotient.inductionOn₃ x y w fun a b c => congrArg z.see (sup_assoc a b c))
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg z.see (inf_comm a b))
  (fun x y w => Quotient.inductionOn₃ x y w fun a b c => congrArg z.see (inf_assoc a b c))
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg z.see (@sup_inf_self _ _ a b))
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg z.see (@inf_sup_self _ _ a b))
end

variable {x y : ∀ i, L i}

lemma see_eq : z.see x = z.see y ↔ z.Null (fun i => rdist (x i) (y i)) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma see_le : z.see x ≤ z.see y ↔ z.Null (fun i => gap (x i) (y i)) := by
  rw [← inf_eq_left]
  change z.see (x ⊓ y) = z.see x ↔ _
  simp only [z.see_eq, Pi.inf_apply, rdist_of_le inf_le_left, gap]

lemma mono (h : ∀ᶠ i in late, x i ≤ y i) : z.see x ≤ z.see y :=
  z.see_le.mpr (z.null _ (h.mono fun _ h => gap_eq_zero.mpr h))

lemma agree (h : ∀ᶠ i in late, x i = y i) : z.see x = z.see y :=
  z.see_eq.mpr (z.null _ (h.mono fun _ h => rdist_eq_zero.mpr h))

lemma monotone : Monotone (z.see (L:=L)) :=
  fun _ _ h => z.mono (Eventually.of_forall h)

lemma see_sup : z.see (fun i => x i ⊔ y i) = z.see x ⊔ z.see y := rfl
lemma see_inf : z.see (fun i => x i ⊓ y i) = z.see x ⊓ z.see y := rfl

lemma rep_le {u : z.View L} (h : u ≤ z.see x) :
    ∃ y, z.see y = u ∧ y ≤ x := by
  obtain ⟨y,rfl⟩ := z.exists_rep u
  exact ⟨y ⊓ x, inf_eq_left.mpr h, inf_le_right⟩

instance : IsModularLattice (z.View L) where
  sup_inf_le_assoc_of_le {u} v {w} h := by
    obtain ⟨x,rfl⟩ := z.exists_rep w
    obtain ⟨y,rfl⟩ := z.exists_rep v
    obtain ⟨a,rfl,le⟩ := z.rep_le h
    exact z.monotone (a:=(a ⊔ y) ⊓ x) (b:=a ⊔ y ⊓ x) (fun i => (sup_inf_assoc_of_le _ (le i)).le)

variable [∀ i, BoundedOrder (L i)]

instance : BoundedOrder (z.View L) where
  top := z.see ⊤
  bot := z.see ⊥
  le_top w := by obtain ⟨x,rfl⟩ := z.exists_rep w; exact z.monotone le_top
  bot_le w := by obtain ⟨x,rfl⟩ := z.exists_rep w; exact z.monotone bot_le

lemma see_top : z.see (L:=L) (fun _ => ⊤) = ⊤ := rfl
lemma see_bot : z.see (L:=L) (fun _ => ⊥) = ⊥ := rfl

def seeHom : BoundedLatticeHom (∀ i, L i) (z.View L) where
  toFun := z.see
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] lemma seeHom_apply : z.seeHom x = z.see x := rfl

end Zoom

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

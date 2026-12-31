module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Fans
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Incidence
public import OAI.NumberTheory.Langlands.AbelShear
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# A local factorization builds flights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Reactor bip
open scoped Ac

variable {C : Ac.{0}} [Abel C]
variable {X R : C}

/-- Station data prime the reactor. `P` and `J` live in `R`;
`h` maps the former ambient into the latter ambient. -/
structure Station (R : C) where
  P : Bool → Sb R
  J : Bool → Sb R
  h : Bool → Bool → Mor R R

def cross (P J : Sb R) (h : Mor R R) : Sb (bip R R) :=
  (shear h).hom.push (P.prod J)

lemma mem_cross (P J : Sb R) (h : Mor R R) (x y : El R) :
    pair x y ∈ cross P J h ↔ x ∈ P ∧ y - h x ∈ J := by
  have m : pair x y ∈ cross P J h ↔ (shear h).inv (pair x y) ∈ P.prod J := by
    generalize pair x y = z
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · exact fun e ↦ ⟨_, e, by simp⟩
  rw [m]
  simp [shear, sub_eq_add_neg]

def Station.furnace (s : Station R) : Incidence (Sb (bip R R)) where
  R := Sb.prod ⊥ ⊤
  P j := (s.P j).prod ⊥
  J k := Sb.prod ⊥ (s.J k)
  T j k := cross (s.P j) (s.J k) (s.h j k)

/-- A lattice-theoretic flight certificate, transportable without any
length hypotheses on the transporting functors. -/
structure Soars {Z : C} (b : Incidence (Sb Z))
    (f : Flights (Sb (bip X Z))) : Prop where
  meetG (j) : f.G j ⊓ Sb.prod ⊤ ⊥ = ⊥
  joinG (j) : f.G j ⊔ Sb.prod ⊤ ⊥ = Sb.prod ⊤ (b.P j)
  under (k) : f.H k ⊓ Sb.prod ⊤ b.R = f.H k
  meetH (k) : f.H k ⊓ Sb.prod ⊥ ⊤ = Sb.prod ⊥ (b.J k)
  joinH (k) : f.H k ⊔ Sb.prod ⊥ ⊤ = ⊤
  inter (j k) : f.G j ⊓ f.H k = ⊥
  crossing (j k) : Edge j k →
    Sb.prod ⊥ ⊤ ⊓ (f.G j ⊔ f.H k) = Sb.prod ⊥ (b.T j k)

namespace Flight

variable {A B : C}
variable (l : Mor A X) (i : Mor A R) (r : Mor X B) (p : Mor R B)

def g : Sb (bip X (bip R R)) :=
  (lift (-l) (lift i 0)).range

lemma mem_g (z) :
    z ∈ g l i ↔ ∃ a, pair (-l a) (pair (i a) (0 : El R)) = z := by
  simp [g, Mor.mem_range]

def h : Sb (bip X (bip R R)) :=
  (snd ≫ₐ fst).ker ⊓ (fst ≫ₐ r - snd ≫ₐ snd ≫ₐ p).ker

lemma mem_h (z) :
    z ∈ h r p ↔ fst.act (snd.act z) = 0 ∧ r (fst.act z) = p (snd.act (snd.act z)) := by
  simp [h, sub_eq_zero]

private lemma g_zero (mono : i.Monic) {z} (gz : z ∈ g l i)
    (e : fst.act (snd.act z) = 0) : z = 0 := by
  obtain ⟨a, rfl⟩ := (mem_g ..).mp gz
  have : a = 0 := mono (by simpa using e)
  simp [this]

lemma meetG (mono : i.Monic) : g l i ⊓ Sb.prod ⊤ ⊥ = ⊥ := by
  apply le_bot_iff.mp
  rintro z ⟨gz, -, hz⟩
  rw [Mor.mem_pull] at hz
  rw [Sb.mem_bot] at hz ⊢
  exact g_zero l i mono gz (by simp [hz])

lemma inter (mono : i.Monic) : g l i ⊓ h r p = ⊥ := by
  apply le_bot_iff.mp
  rintro z ⟨gz, hz⟩
  exact Sb.mem_bot.mpr (g_zero l i mono gz ((mem_h ..).mp hz).1)

lemma joinG : g l i ⊔ Sb.prod ⊤ ⊥ = Sb.prod ⊤ (i.range.prod ⊥) := by
  apply le_antisymm
  · apply sup_le
    · intro z gz
      obtain ⟨a, rfl⟩ := (mem_g ..).mp gz
      simp [Mor.mem_range]
    · intro z
      simp
      intro e
      simp [e]
  · rintro z ⟨-, a', w⟩
    obtain ⟨a, e⟩ := a'
    rw [Mor.mem_pull, Sb.mem_bot] at w
    apply Sb.mem_sup_iff.mpr
    refine ⟨_, (mem_g ..).mpr ⟨a, rfl⟩, ?_⟩
    simp [e, ← w]

lemma under : h r p ⊓ Sb.prod ⊤ (Sb.prod ⊥ ⊤) = h r p := by
  apply inf_eq_left.mpr
  intro z
  simp [mem_h]
  exact fun e _ ↦ e

lemma meetH : h r p ⊓ Sb.prod ⊥ ⊤ = Sb.prod ⊥ (Sb.prod ⊥ p.ker) := by
  apply Sb.ext
  intro z
  by_cases e : fst.act z = 0
  · simp [mem_h, e, eq_comm]
  · simp [e]

lemma joinH (epi : p.Epic) : h r p ⊔ Sb.prod ⊥ ⊤ = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨y, e⟩ := epi (r (fst.act z))
  apply Sb.mem_sup_iff.mpr
  exact ⟨pair (fst.act z) (pair 0 y), by simp [mem_h, e], by simp⟩

lemma crossing (f : Mor R R) (e : l ≫ₐ r = i ≫ₐ f ≫ₐ p) :
    Sb.prod ⊥ ⊤ ⊓ (g l i ⊔ h r p) = Sb.prod ⊥ (cross i.range p.ker f) := by
  apply Sb.ext
  intro z
  rw [← pair_eta z, ← pair_eta (snd.act z)]
  generalize fst.act z = x, fst.act (snd.act z) = y, snd.act (snd.act z) = u
  have fac (a) : r (l a) = p (f (i a)) := by
    simpa using congrArg (fun m : Mor A B ↦ m a) e
  simp [mem_cross, Mor.mem_range, Sb.mem_sup_iff, mem_g, mem_h, sub_eq_zero]
  rintro rfl
  simp [fac]
  constructor
  · rintro ⟨a, rfl, e⟩
    exact ⟨⟨a, rfl⟩, e.symm⟩
  · rintro ⟨⟨a, rfl⟩, e⟩
    exact ⟨a, rfl, e.symm⟩

end Flight

open Flight in
lemma Station.soars (s : Station R) (fans : Fans X s.P s.J s.h) :
    ∃ f : Flights (Sb (bip X (bip R R))), Soars s.furnace f := by
  obtain ⟨_, _, i, p, l, r, mono, epi, ran, ker, eq⟩ := fans
  refine ⟨⟨fun j ↦ g (l j) (i j), fun k ↦ Flight.h (r k) (p k)⟩, ?_⟩
  constructor
  · exact fun j ↦ meetG _ _ (mono j)
  · intro j
    simpa only [furnace, ran] using joinG (l j) (i j)
  · exact fun _ ↦ under ..
  · intro k
    simpa only [furnace, ker] using meetH (r k) (p k)
  · exact fun k ↦ joinH _ _ (epi k)
  · exact fun j _ ↦ inter _ _ _ _ (mono j)
  · intro j k e
    simpa only [furnace, ran, ker] using crossing _ _ _ _ _ (eq j k e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull

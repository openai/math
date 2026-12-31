module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.WittVector.Complete

/-!
# A frame for the second step

For the elementary modification `Y` of `Λ = W(k)²` given by a line
`K ⊆ k² = E`, identify
`Y/pY ≃ (E/K) ⊕ K`
using coordinatewise Teichmüller lifts.
Over a perfect field.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FixedInput

open WittVector

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
local notation "W" => WittVector p k
local notation "Λ" => W × W
local notation "E" => k × k
local notation "ρ" => (constantCoeff : W →+* k)

@[expose] public section

/-- Reduction. -/
def red : Λ →ₛₗ[ρ] E where
  toFun w := (constantCoeff w.1, constantCoeff w.2)
  map_add' _ _ := Prod.ext (map_add ..) (map_add ..)
  map_smul' _ _ := Prod.ext (map_mul ..) (map_mul ..)

/-- Coordinate lift. -/
def lifts (v : E) : Λ := (teichmuller p v.1, teichmuller p v.2)

/-- Down-step lattice. -/
def down (K : Submodule k E) : Submodule W Λ := K.comap (red p)

structure Frame (K : Submodule k E) where
  read : down p K →ₛₗ[ρ] ((E ⧸ K) × K)
  onto : Function.Surjective read
  ker : ∀ w, read w = 0 ↔ ∃ y, w = (p : W) • y
  normal : ∀ w (v : K) (b : Λ), w.1 = lifts p v + (p : W) • b →
    read w = (K.mkQ (red p b), v)
  second : ∀ w, (read w).2.val = red p w.val

end

public lemma red_lifts (v : E) : red p (lifts p v) = v := rfl

lemma lifts_smul (a : k) (v : E) :
    lifts p (a • v) = teichmuller p a • lifts p v :=
  Prod.ext (map_mul ..) (map_mul ..)

public lemma lifts_zero : lifts p (0 : E) = 0 :=
  Prod.ext (teichmuller_zero p) (teichmuller_zero p)

variable [CharP k p]

public lemma red_p (b : Λ) : red p ((p : W) • b) = 0 := by
  rw [LinearMap.map_smulₛₗ, map_natCast, CharP.cast_eq_zero, zero_smul]

variable [PerfectRing k p]

lemma dvd_p (a : W) (ha : ρ a = 0) : (p : W) ∣ a :=
  Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero a).2 ha)

public lemma red_zero (w : Λ) : red p w = 0 ↔ ∃ b, w = (p : W) • b := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := dvd_p p w.1 (congrArg Prod.fst h)
    obtain ⟨v, hv⟩ := dvd_p p w.2 (congrArg Prod.snd h)
    exact ⟨(u, v), Prod.ext hu hv⟩
  · rintro ⟨_, rfl⟩; exact red_p p _

lemma inj_p (u v : Λ) (h : (p : W) • u = (p : W) • v) : u = v := by
  rw [← sub_eq_zero, ← smul_sub] at h
  have f (x : W) (h : p * x = 0) : x = 0 :=
    eq_zero_of_p_mul_eq_zero _ (by rwa [mul_comm])
  exact sub_eq_zero.mp (Prod.ext (f _ (congrArg Prod.fst h)) (f _ (congrArg Prod.snd h)))

variable (K : Submodule k (k × k))

lemma hasTail (w : Λ) : ∃ b, w = lifts p (red p w) + (p : W) • b := by
  obtain ⟨b, hb⟩ := (red_zero p (w - lifts p (red p w))).mp
    (by rw [map_sub, red_lifts, sub_self])
  exact ⟨b, sub_eq_iff_eq_add'.mp hb⟩

/-- First component: subtract the lift, divide by p, read modulo K. -/
def off (w : Λ) : E ⧸ K := K.mkQ (red p (hasTail p w).choose)

lemma off_normal (v : E) (b : Λ) :
    off p K (lifts p v + (p : W) • b) = K.mkQ (red p b) := by
  unfold off
  congr 2
  have h := (hasTail p (lifts p v + (p : W) • b)).choose_spec
  rw (occs := .pos [1]) [show red p (lifts p v + (p : W) • b) = v by
    rw [map_add, red_lifts, red_p, add_zero]] at h
  exact inj_p p _ _ (add_left_cancel h).symm

lemma off_repr (v : K) (a : W) (b : Λ) :
    off p K (a • lifts p v + (p : W) • b) = K.mkQ (red p b) := by
  -- absorb the higher terms of a into b; these read zero modulo K
  obtain ⟨c, hc⟩ := dvd_p p (a - teichmuller p (ρ a)) (by rw [map_sub]; exact sub_self _)
  have hc' : a = teichmuller p (ρ a) + (p : W) * c := sub_eq_iff_eq_add'.mp hc
  rw [hc', add_smul, ← lifts_smul, mul_smul, add_assoc, ← smul_add, off_normal,
    map_add, LinearMap.map_smulₛₗ, red_lifts, map_add]
  have h0 : K.mkQ (ρ c • v.val) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
    (K.smul_mem _ v.property)
  rw [h0, zero_add]

/-- Additivity uses cyclicity. -/
lemma off_add (hK : ∃ g : K, ∀ v : K, ∃ a : k, a • g = v)
    (u v : Λ) (hu : u ∈ down p K) (hv : v ∈ down p K) :
    off p K (u + v) = off p K u + off p K v := by
  obtain ⟨g, hg⟩ := hK
  have rep (u : Λ) (hu : u ∈ down p K) :
      ∃ (a : W) (b : Λ), u = a • lifts p g + (p : W) • b := by
    obtain ⟨c, hc⟩ := hg ⟨red p u, hu⟩
    obtain ⟨b, hb⟩ := hasTail p u
    refine ⟨teichmuller p c, b, ?_⟩
    rw [← lifts_smul, show c • g.val = red p u from congrArg Subtype.val hc]
    exact hb
  obtain ⟨_, _, rfl⟩ := rep u hu
  obtain ⟨_, _, rfl⟩ := rep v hv
  rw [off_repr, off_repr, add_add_add_comm, ← add_smul, ← smul_add, off_repr, map_add, map_add]

lemma off_smul (a : W) (u : Λ) (hu : u ∈ down p K) :
    off p K (a • u) = ρ a • off p K u := by
  let v : K := ⟨red p u, hu⟩
  obtain ⟨b, hb⟩ := hasTail p u
  change u = lifts p v + _ at hb
  rw [hb, off_normal, smul_add, smul_comm a, off_repr, LinearMap.map_smulₛₗ, map_smul]

public lemma frame_nonempty (hK : ∃ g : K, ∀ v : K, ∃ a : k, a • g = v) :
    Nonempty (Frame p K) := by
  let f : down p K →ₛₗ[ρ] ((E ⧸ K) × K) := {
    toFun w := (off p K w, ⟨red p w, w.property⟩)
    map_add' x y := Prod.ext (off_add p K hK _ _ x.property y.property)
      (Subtype.ext (map_add ..))
    map_smul' a x := Prod.ext (off_smul p K a x x.property)
      (Subtype.ext (LinearMap.map_smulₛₗ ..)) }
  have normal (w : down p K) (v : K) (b : Λ) (hw : w.val = lifts p v + (p : W) • b) :
      f w = (K.mkQ (red p b), v) := by
    refine Prod.ext (show off p K w = K.mkQ (red p b) from ?_)
      (Subtype.ext (show red p w = v.val from ?_))
    · rw [hw, off_normal]
    · rw [hw, map_add, red_lifts, red_p, add_zero]
  refine ⟨⟨f, ?_, ?_, normal, fun _ => rfl⟩⟩
  · rintro ⟨t, v⟩
    obtain ⟨b, rfl⟩ := K.mkQ_surjective t
    let w := lifts p v + (p : W) • lifts p b
    have hw : red p w = v.val := by dsimp [w]; rw [map_add, red_lifts, red_p, add_zero]
    have mem : red p w ∈ K := hw.symm ▸ v.property
    exact ⟨⟨w, mem⟩, normal _ v (lifts p b) rfl⟩
  · intro w
    constructor
    · intro h
      have hw : red p w.val = 0 := congrArg (fun z => z.2.val) h
      obtain ⟨b, hb⟩ := (red_zero p w.val).mp hw
      rw [normal w 0 b (by rw [ZeroMemClass.coe_zero, lifts_zero, zero_add]; exact hb)] at h
      have mem : red p b ∈ K := (Submodule.Quotient.mk_eq_zero K).mp (congrArg Prod.fst h)
      exact ⟨⟨b, mem⟩, Subtype.ext hb⟩
    · rintro ⟨_, rfl⟩
      rw [LinearMap.map_smulₛₗ, map_natCast, CharP.cast_eq_zero, zero_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.FixedInput

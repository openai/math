module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Probe
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Complexity
public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage

/-!
# Certificates on a grid

We use semialgebraic loops to evaluate monodromy in the effective
part of measurement. In particular we use polygonal paths to
certify the complexity bound. By carrier existence, a finite grid
alphabet suffices both to generate all monodromy and to estimate on
all short loops. This file defines the certificates `GoodGrid` (for
the monodromy condition) and `BoundsGrid` (for complexity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Curves Curves.Kernel Path.Homotopic.Quotient Matrix

variable {B : L.Base} {R : ℕ}

namespace Grid

/-- Labels for a corner of the polygon. -/
abbrev Corner (R : ℕ) := Option (Fin (2 * R^5 + 1) × Fin (2 * R^5 + 1))

def off (R : ℕ) (i : Fin (2 * R^5 + 1)) : ℤ := i.val - (R : ℤ)^5

def coord (B : L.Base) : Corner R → ℂ
  | none => B.a
  | some (u,v) => (off R u + off R v * Complex.I) / (R:ℂ)^3

lemma corner_surj (x : B.plane) (hx : Vertex R B.anchor x) :
    ∃ c : Corner R, coord B c = x := by
  rcases hx with rfl | hx
  · exact ⟨none, rfl⟩
  · rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.ceil_natCast, Nat.ceil_natCast] at hx
    obtain ⟨u,v,hu,hv,e⟩ := hx
    have aux (a : ℤ) (ha : |a| ≤ ((R^5:ℕ) : ℤ)) :
        ∃ i, off R i = a := by
      rw [abs_le] at ha
      refine ⟨⟨(a + ((R^5:ℕ) : ℤ)).toNat, by omega⟩, ?_⟩
      simp only [off]
      rw [← Nat.cast_pow]
      omega
    obtain ⟨i,rfl⟩ := aux _ hu
    obtain ⟨j,rfl⟩ := aux _ hv
    exact ⟨some (i,j), by rw [e, Nat.cast_pow]; rfl⟩

def Eligible (B : L.Base) (R : ℕ) (c : Fin (R^30 + 1) → Corner R) : Prop :=
  (∀ i, coord B (c i) ∈ B.plane) ∧
  coord B (c 0) = B.a ∧
  coord B (c (Fin.last _)) = B.a ∧
  ∀ i : Fin (R^30), segment ℝ (coord B (c i.castSucc)) (coord B (c i.succ)) ⊆ B.plane

abbrev Letter (B : L.Base) (R : ℕ) := Subtype (Eligible B R)

def vertices (c : Letter B R) (i : Fin (R^30 + 1)) : B.plane := ⟨coord B (c.val i), c.prop.1 i⟩

def read (c : Letter B R) : B.Loop :=
  (polygon (vertices c)).cast (Subtype.ext c.prop.2.1.symm) (Subtype.ext c.prop.2.2.1.symm)

lemma alphabet (K : Carrier R B.anchor) (p : B.Loop) (hp : p ∈ K.letters) :
    ∃ c : Letter B R, read c = p := by
  have h := K.letter_grid hp
  rw [← Nat.cast_pow, Nat.ceil_natCast] at h
  obtain ⟨v,h0,hl,e,hv,he⟩ := h.polygon
  have hv' (i) : Vertex R B.anchor (v i) := by
    by_cases h : i = 0
    · exact .inl (h ▸ h0.symm)
    by_cases h' : i = Fin.last _
    · exact .inl (h' ▸ hl.symm)
    exact hv i (by have := Fin.val_zero (n := R^30 + 1); omega)
      (by have := Fin.val_last (R^30); omega)
  choose c hc using fun i => corner_surj (v i) (hv' i)
  let d : Letter B R := ⟨c,
    fun i => hc i ▸ (v i).prop,
    by rw [hc, ← h0],
    by rw [hc, ← hl],
    fun i => by rw [hc, hc]; exact (he i).segment_subset⟩
  have hd : vertices d = v := funext fun i => Subtype.ext (hc i)
  refine ⟨d, ?_⟩
  clear_value d
  subst v
  exact e

def walk (l : List (Letter B R)) : B.Loop :=
  l.foldr (fun c p => p.trans (read c)) (.refl _)

lemma walk_surjective [CarrierClaim] (hR : L.JetGeometry B R) (p : B.Loop) :
    ∃ l : List (Letter B R), walk l = p := by
  obtain ⟨K⟩ := CarrierClaim.carrier hR.toGeometry hR.anchor
  obtain ⟨n, hn⟩ := K.word_exists p
  exact words_induction
    (P := fun _ q => ∃ l : List (Letter B R), walk l = q)
    ⟨[], rfl⟩
    (by
      rintro _ _ ⟨l, rfl⟩ q hq
      obtain ⟨c,rfl⟩ := alphabet K q hq
      exact ⟨c :: l, rfl⟩)
    hn

end Grid

namespace M.Probe

variable {U F T : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    [Fintype T] [DecidableEq T]
variable (P : Probe B U F T)

def HasMon : Prop :=
  ∀ p q : B.Loop, P.mon (p.trans q) = P.mon q * P.mon p

def GoodGrid (R : ℕ) : Prop :=
  ∀ c : Grid.Letter B R, IsGood (P.monQ (Grid.read c)).val P.b.val P.b.val 1 1

def BoundsGrid (R A : ℕ) : Prop :=
  R ≤ A ∧ Fintype.card F + Fintype.card T ≤ A ∧
  (∀ i, |readVec P.η i| ≤ A) ∧
  (∀ c : Grid.Letter B R, ∀ i j,
    |(P.mon (Grid.read c))⁻¹.val.toBlocks₂₂ᵀ i j| ≤ A)

variable {P}

open Filter

theorem exists_boundsGrid (P : Probe B U F T) (R : ℕ) : ∃ A, P.BoundsGrid R A := by
  apply Eventually.exists (f := atTop)
  simp only [BoundsGrid, eventually_and, eventually_all]
  refine ⟨eventually_ge_atTop _, eventually_ge_atTop _, fun i => ?_, fun c i j => ?_⟩ <;>
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

variable [CarrierClaim] (hR : L.JetGeometry B R)
include hR

theorem good_iff (hmon : P.HasMon) :
    (∀ p, IsGood (P.monQ p).val P.b.val P.b.val 1 1) ↔ P.GoodGrid R := by
  refine ⟨fun h _ => h _, fun h p => ?_⟩
  obtain ⟨l,rfl⟩ := Grid.walk_surjective hR p
  induction l with
  | nil =>
    have he : P.mon (.refl _) = 1 := by
      apply mul_left_cancel (a := P.mon (.refl _))
      rw [← hmon, refl_trans, mul_one]
    rw [show Grid.walk ([] : List (Grid.Letter B R)) = .refl _ from rfl, monQ, he,
      map_one, Units.val_one]
    exact IsGood.one _
  | cons c l ih =>
    rw [show Grid.walk (c :: l) = (Grid.walk l).trans (Grid.read c) from rfl, monQ,
      hmon, map_mul, Units.val_mul]
    simpa only [one_mul] using (h c).mul ih

theorem complexity_of_grid (hmon : P.HasMon) {A : ℕ} (hb : P.BoundsGrid R A)
    (h : P.Valid) (s : ℂ) : (P.flat h s).Complexity (A^2) := by
  obtain ⟨K⟩ := CarrierClaim.carrier hR.toGeometry hR.anchor
  refine (P.flat h s).complexity_of_carrier ?_ K A
    (hR.mono (Nat.cast_le.mpr hb.1)) hb.2.1 ?_ ?_
  · intro p q
    exact ((h.flag _).extGL_congr _ (hmon p q)).trans ((h.flag _).extGL_mul _)
  · intro i
    rw [Int.norm_eq_abs]
    exact_mod_cast hb.2.2.1 i
  · intro p hp i j
    obtain ⟨c,rfl⟩ := Grid.alphabet K p hp
    rw [Int.norm_eq_abs]
    exact_mod_cast hb.2.2.2 c i j

end M.Probe
end OAI.NumberTheory.Transcendence.MumfordTate

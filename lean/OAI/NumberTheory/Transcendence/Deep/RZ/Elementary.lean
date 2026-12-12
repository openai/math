module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.ModSh.QuotientRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Constancy on RZ spaces: statement in degree zero

Let `V` be a valuation ring of an algebraically closed field `k` of
characteristic zero, let `Ω` be an algebraically closed extension, and let
`X` be the Riemann–Zariski space of valuation subrings of `Ω` containing
`V`. Then the canonical map

  `V/n → Γ(X, O/n)`

is a bijection. Here we give two statements (assembly nodes), one in
terms of global sections and one in terms of families of representatives,
and derive the latter from the former. Injectivity is easy and does not
require algebraic closedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Filter Topology

variable {k Ω : Type} [Field k] [Field Ω]

/-- The canonical map from `V/n` to global sections over the relative space. -/
def baseMod (f : k →+* Ω) (V : ValuationSubring k) (n : ℕ) :
    V ⧸ Ideal.span {(n : V)} →+* ((sheaf (inclBase f V)).mod n).Sections :=
  (sheaf _).sectionsModNat (base f V) n

def Constant : Prop :=
  ∀ {k Ω : Type} [Field k] [Field Ω] [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]
    (f : k →+* Ω) (V : ValuationSubring k) (n : ℕ), n ≠ 0 →
      Function.Bijective (baseMod f V n)

def Elementary : Prop :=
  ∀ {k Ω : Type} [Field k] [Field Ω] [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]
    (f : k →+* Ω) (V : ValuationSubring k) (n : ℕ) (_ : n ≠ 0)
    (s : over (f '' (V : Set k)) → Ω)
    (_ : ∀ x, s x ∈ x.1.1)
    (_ : ∀ x, ∀ᶠ y in 𝓝 x, (s y - s x) / n ∈ y.1.1),
      ∃ a ∈ V, ∀ x, (s x - f a) / n ∈ x.1.1

theorem baseMod_mk (f : k →+* Ω) (V : ValuationSubring k) (n : ℕ) (a : V) :
    baseMod f V n (Ideal.Quotient.mk _ a) =
      ((sheaf _).mkMod n).sections (base f V a) := rfl

theorem natCast_dvd_iff (V : ValuationSubring k) (n : ℕ) (hn : (n : k) ≠ 0) (x : V) :
    (n : V) ∣ x ↔ (x : k) / n ∈ V := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [mul_div_cancel_left₀ _ hn]
  · exact fun h => ⟨⟨_,h⟩,Subtype.ext (by simp [mul_div_cancel₀ _ hn])⟩

section

variable {X : Type} [TopologicalSpace X] (r : C(X, RZ k))

theorem mkMod_eq_iff (n : ℕ) (hn : (n : k) ≠ 0) (x : X) (a b : (r x).1) :
    (sheaf r).mkMod n x a = (sheaf r).mkMod n x b ↔
      ((a : k) - b) / n ∈ (r x).1 := by
  rw [← sub_eq_zero, ← map_sub, RingSh.mkMod_eq_zero]
  exact natCast_dvd_iff _ _ hn (a - b)

theorem regAt_mod_iff (n : ℕ) (hn : (n : k) ≠ 0)
    (s : ∀ x, (r x).1) (x : X) :
    ((sheaf r).mod n).RegAt x (fun y => (sheaf r).mkMod n y (s y)) ↔
      ∀ᶠ y in 𝓝 x, ((s y : k) - s x) / n ∈ (r y).1 := by
  have he := eventually_ratSec r (s x).2
  have hh := ((sheaf r).mkMod n).good.regAt (regAt_ratSec r (s x).2)
  constructor
  · intro h
    have e := Sheets.RegAt.eventuallyEq h hh <|
      congrArg ((sheaf r).mkMod n x) (Subtype.ext he.self_of_nhds.symm)
    filter_upwards [he, e] with y he e
    simpa only [he] using (mkMod_eq_iff r n hn _ _ _).mp e
  · intro h
    apply hh.congr
    filter_upwards [he,h] with y he h
    exact Eq.symm ((mkMod_eq_iff r n hn _ _ _).mpr (by simpa only [he]))

theorem global_mod_iff (n : ℕ) (hn : (n : k) ≠ 0)
    (s : ∀ x, (r x).1) :
    ((sheaf r).mod n).sheets.Global (fun y => (sheaf r).mkMod n y (s y)) ↔
      ∀ x, ∀ᶠ y in 𝓝 x, ((s y : k) - s x) / n ∈ (r y).1 := by
  rw [Sheets.global_iff_regAt]
  exact forall_congr' (regAt_mod_iff r n hn s)

end

theorem Elementary.assemblyStep : Constant → Elementary := by
  intro H k Ω _ _ _ _ _ f V n hn s hs hh
  have hne : (n : Ω) ≠ 0 := by simpa using ((map_ne_zero f).mpr (Nat.cast_ne_zero.mpr hn))
  let r := inclBase f V
  have hg := (global_mod_iff r n hne (fun x => ⟨s x, hs x⟩)).mpr hh
  obtain ⟨q,hq⟩ := (H f V n hn).2 (((sheaf r).mod n).sheets.mkGlobal _ hg)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [baseMod_mk] at hq
  refine ⟨a, a.2, fun x => ?_⟩
  exact (mkMod_eq_iff r n hne x ⟨_, hs x⟩ (base f V a x ())).mp
    (congrArg (fun t : ((sheaf r).mod n).Sections => t x ()) hq.symm)

theorem baseMod_injective (f : k →+* Ω) (V : ValuationSubring k)
    (n : ℕ) (hn : (n : k) ≠ 0) :
    Function.Injective (baseMod f V n) := by
  have hne : (n : Ω) ≠ 0 := by simpa using (map_ne_zero f).mpr hn
  obtain ⟨W,hW⟩ := exists_extension f V
  let x : over (f '' (V : Set k)) :=
    ⟨⟨W⟩, by rintro _ ⟨a,ha,rfl⟩; rw [← hW] at ha; exact ha⟩
  rintro q q' e
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective q'
  rw [baseMod_mk, baseMod_mk] at e
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, natCast_dvd_iff _ _ hn]
  have : f (((a - b : V) : k) / n) ∈ W := by
    change f (((a : k) - b)/n) ∈ _
    rw [map_div₀, map_natCast, map_sub]
    exact (mkMod_eq_iff (inclBase f V) n hne x (base f V a x ()) (base f V b x ())).mp
      (congrArg (fun t : ((sheaf (inclBase f V)).mod n).Sections => t x ()) e)
  change _ ∈ W.comap f at this
  rw [hW] at this
  exact this

end OAI.NumberTheory.Transcendence.RZ

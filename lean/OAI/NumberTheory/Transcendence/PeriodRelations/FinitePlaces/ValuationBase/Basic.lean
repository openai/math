module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.MixedSite.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.SmoothSite
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.ValuationRing
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic


@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

/-- Base rings in our specialization setup. -/
structure ValuationBase where
  p : ℕ
  [prime : Fact p.Prime]
  O : Type
  η : Type
  σ : Type
  [ring : CommRing O]
  [dom : IsDomain O]
  [vr : ValuationRing O]
  [charO : CharZero O]
  [geta : Field η]
  [genAlgebra : Algebra O η]
  [charη : CharZero η]
  [clη : IsAlgClosed η]
  [spec : Field σ]
  [charσ : CharP σ p]
  [clσ : IsAlgClosed σ]
  [away : IsLocalization.Away (p : O) η]
  /-- Reduction to the residue field. -/
  i : O →+* σ
  i_surj : Function.Surjective i
  [i_local : IsLocalHom i]
  nilstep (x : O) : i x = 0 → ∃ n : ℕ, (p : O) ∣ x ^ n

namespace ValuationBase

attribute [instance] prime ring dom vr charO geta genAlgebra charη clη
  spec charσ clσ away i_local

variable (s : ValuationBase)

/-- Generic embedding. -/
abbrev j : s.O →+* s.η := algebraMap _ _

abbrev S : Scheme := Sp s.O
abbrev E : Scheme := Sp s.η
abbrev Z : Scheme := Sp s.σ

@[implicit_reducible] def gen : s.E ⟶ s.S := Sp.map s.j
@[implicit_reducible] def spc : s.Z ⟶ s.S := Sp.map s.i

instance : IsOpenImmersion s.gen := IsOpenImmersion.of_isLocalization (s.p : s.O)
instance : IsClosedImmersion s.spc := IsClosedImmersion.spec_of_surjective _ s.i_surj

theorem p_ne : (s.p : s.O) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out (p := s.p.Prime)).ne_zero

@[simp] theorem i_p : s.i s.p = 0 := by rw [map_natCast, CharP.cast_eq_zero]

theorem gen_range : Set.range s.gen =
    (PrimeSpectrum.basicOpen (s.p : s.O) : Set (PrimeSpectrum s.O)) :=
  PrimeSpectrum.localization_away_comap_range s.η _

theorem complementary : Set.range s.spc = (Set.range s.gen)ᶜ := by
  rw [gen_range]
  change Set.range (PrimeSpectrum.comap s.i) = _
  rw [range_comap_of_surjective _ _ s.i_surj]
  ext x
  change (_ ↔ ¬ (s.p : s.O) ∉ x.asIdeal)
  rw [not_not]
  refine ⟨fun h => h (show (s.p : s.O) ∈ RingHom.ker s.i from s.i_p), ?_⟩
  intro hx a ha
  obtain ⟨n,h⟩ := s.nilstep a ha
  exact x.isPrime.mem_of_pow_mem n (x.asIdeal.mem_of_dvd h hx)

/-- Morphism of slots. -/
structure Change (s t : ValuationBase) where
  hp : s.p = t.p
  base : s.O →+* t.O
  eta : s.η →+* t.η
  sig : s.σ →+* t.σ
  j_square : eta.comp s.j = t.j.comp base
  i_square : sig.comp s.i = t.i.comp base

open LocalMotives

abbrev g : Sm s.S ⥤ Sm s.E := Sm.pull s.gen
abbrev mix := MixedSite s.g

variable {s}
namespace Change

variable {t : ValuationBase} (f : Change s t)

abbrev mS := Sp.map f.base
abbrev mE := Sp.map f.eta
abbrev mZ := Sp.map f.sig

theorem gen : f.mE ≫ s.gen = t.gen ≫ f.mS := by
  unfold mE ValuationBase.gen mS
  rw [← Sp.map_comp, ← Sp.map_comp, f.j_square]
theorem spc : f.mZ ≫ s.spc = t.spc ≫ f.mS := by
  unfold mZ ValuationBase.spc mS
  rw [← Sp.map_comp, ← Sp.map_comp, f.i_square]

def square : Sm.pull f.mS ⋙ t.g ≅ s.g ⋙ Sm.pull f.mE :=
  Sm.pullComp _ _ _ f.gen.symm ≪≫ (Sm.pullComp _ _ _ rfl).symm

abbrev push : s.mix ⥤ t.mix := MixedSite.push _ _ f.square.hom

end Change

/-! ### Principal slots -/

section

open IsLocalRing EffectivePlaces

variable (p : ℕ) [Fact p.Prime]

theorem away_integers : IsLocalization.Away (p : integers (Qpbar p)) (Qpbar p) := by
  have nz : (p : (Qpbar p)) ≠ 0 := by
    have := charZero p (Qpbar p)
    exact Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  refine .mk _ ?_ ?_ (fun a b h => ⟨0, by rw [show a = b from Subtype.ext h]⟩)
  · rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr nz
  · intro x
    have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p (Qpbar p))).const_mul x
    rw [mul_zero] at t
    obtain ⟨n, hn⟩ := (t.eventually ((isOpen_integers (Qpbar p)).mem_nhds (integers (Qpbar p)).zero_mem)).exists
    exact ⟨n, ⟨_, hn⟩, by rw [map_natCast]; rfl⟩

theorem nilstep_int (x : integers (Qpbar p))
    (h : residue _ x = 0) : ∃ n : ℕ, (p : integers (Qpbar p)) ∣ x ^ n := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (residue_eq_zero_iff_norm.mp h)
  have hp : (p : Qpbar p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨n, hn⟩ := (t.eventually (ge_mem_nhds (norm_pos_iff.mpr hp))).exists
  refine ⟨n, Ideal.mem_span_singleton.mp (mem_span_iff_norm_le.mpr ?_)⟩
  simpa using hn

/-- Algebraic closure of the local field. -/
@[implicit_reducible] def localP : ValuationBase where
  p := p
  O := integers (Qpbar p)
  η := Qpbar p
  σ := res (Qpbar p)
  away := away_integers p
  i := residue _
  i_surj := residue_surjective
  nilstep := nilstep_int p

variable {p}
variable (ι : qbar →+* Qpbar p)

/-- Algebraic numbers. -/
@[implicit_reducible] def alg : ValuationBase where
  p := p
  O := Oalg ι
  η := qbar
  σ := res (Qpbar p)
  away := Oalg.away_p ι
  i := Oalg.reduce ι
  i_surj := Oalg.reduce_surjective ι
  nilstep x h := by
    obtain ⟨n,hn⟩ := nilstep_int p (Oalg.lift ι x) h
    refine ⟨n, (Oalg.dvd_iff ι ..).mpr ?_⟩
    rw [← Oalg.coe_lift, ← Oalg.coe_lift, map_pow, map_natCast]
    exact mem_span_iff_norm_le.mp (Ideal.mem_span_singleton.mpr hn)

/-- Extension respecting our identification on the special fiber. -/
@[implicit_reducible] def extend : Change (alg ι) (localP p) where
  hp := rfl
  base := Oalg.lift ι
  eta := ι
  sig := RingHom.id _
  j_square := by ext; rfl
  i_square := by ext; rfl

end

end ValuationBase

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

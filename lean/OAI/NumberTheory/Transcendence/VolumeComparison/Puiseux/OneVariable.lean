module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic

/-!
# The one-variable case
`strand`: the case of one variable.
`laurent`: include in many variables.
Evaluation formulas stated using tsum (for use with
e.g. `MumfordTate.Laurent.Complex` or `PeriodRelations.Observatory.EtaleCatch`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open scoped LaurentSeries
open HahnSeries

variable {K : Type*} [CommRing K]

local notation "oneIx" => (AddEquiv.funUnique Unit ℤ)

def strand : K⸨X⸩ →+* Puiseux Unit K :=
  embDomainRingHom (oneIx).symm.toAddMonoidHom (oneIx).symm.injective
    (fun _ _ => ⟨fun h => h (), fun h _ => h⟩)

@[simp] theorem coeff_strand (f : K⸨X⸩) (a) :
    (strand f).coeff a = f.coeff (a ()) := by
  exact embDomain_coeff (a := a ())

@[simp] theorem strand_single (n) (r : K) :
    strand (single n r) = single (fun _ => n) r :=
  embDomain_single

theorem strand_C (r : K) : strand (C r) = C r := embDomainRingHom_C

theorem strand_bijective : Function.Bijective (strand (K := K)) := by
  refine ⟨embDomain_injective, fun f => ⟨embDomain
    { toFun := oneIx, inj' := (oneIx).injective
      map_rel_iff' := ⟨fun h _ => h, fun h => h ()⟩ } f, ?_⟩⟩
  ext a
  rw [coeff_strand]
  exact embDomain_coeff

variable {J W : Type*} [NormedField W] (σ : K →+* W)

theorem term_strand (f : K⸨X⸩) (z a) :
    term σ z (strand f) a = σ (f.coeff (a ())) * z () ^ a () := by
  simp [term, mon]

theorem eval_strand (f : K⸨X⸩) (z) :
    eval σ z (strand f) = ∑' n, σ (f.coeff n) * z () ^ n := by
  simp only [eval, term_strand]
  exact (Equiv.funUnique Unit ℤ).tsum_eq (fun n => σ (f.coeff n) * z () ^ n)

theorem absolute_strand (f : K⸨X⸩) (z) :
    Absolute σ z (strand f) ↔
      (z () = 0 → f.HasOrder 0) ∧
      Summable (fun n => ‖σ (f.coeff n) * z () ^ n‖) := by
  have H : Summable (fun a => ‖term σ z (strand f) a‖) ↔
      Summable (fun n => ‖σ (f.coeff n) * z () ^ n‖) := by
    simp only [term_strand]
    exact (Equiv.funUnique Unit ℤ).summable_iff (f := fun n => ‖σ (f.coeff n) * z () ^ n‖)
  constructor
  · intro h
    refine ⟨fun hz => LaurentSeries.hasOrder_iff.mpr fun n hn => ?_, H.mp h.summable⟩
    by_contra hf
    exact hn.not_ge (h.regular (fun _ => n) (by simpa) () hz)
  · exact fun h => ⟨fun a ha _ hz => (h.1 hz).le (by simpa using ha), H.mpr h.2⟩

variable (j : J)

def laurent : K⸨X⸩ →+* Puiseux J K :=
  (rename (.punit j)).comp strand

theorem laurent_injective : Function.Injective (laurent (K := K) j) :=
  (rename_injective _).comp strand_bijective.injective

@[simp] theorem laurent_C (r : K) : laurent j (C r) = C r := by
  rw [laurent, RingHom.comp_apply, strand_C, rename_C]

section
variable [DecidableEq J]

theorem pad_punit {A : Type*} [AddMonoid A] (f : Unit → A) :
    pad (.punit j) f = Pi.single j (f ()) := by
  ext i
  by_cases e : i = j
  · subst i; rw [Pi.single_eq_same]; exact pad_apply _ _ ()
  rw [pad_off, Pi.single_eq_of_ne e]
  rintro ⟨_,rfl⟩
  exact e rfl

theorem laurent_single (n) (r : K) :
    laurent j (single n r) = single (Pi.single j n) r := by
  rw [laurent, RingHom.comp_apply, strand_single, rename_single, pad_punit]

@[simp] theorem coeff_laurent (f : K⸨X⸩) (n) :
    (laurent j f).coeff (Pi.single j n) = f.coeff n := by
  rw [laurent, RingHom.comp_apply, ← pad_punit _ (fun _ => n), coeff_rename, coeff_strand]

theorem coeff_laurent_off (f : K⸨X⸩) {a} (ha : a ∉ Set.range (Pi.single j)) :
    (laurent j f).coeff a = 0 := by
  rw [laurent, RingHom.comp_apply, coeff_rename_off]
  rintro ⟨_,rfl⟩
  exact ha ⟨_, (pad_punit ..).symm⟩

end

theorem eval_laurent [Fintype J] (f : K⸨X⸩) (z) :
    eval σ z (laurent j f) = ∑' n, σ (f.coeff n) * z j ^ n := by
  rw [laurent, RingHom.comp_apply, eval_rename]
  exact eval_strand ..

theorem absolute_laurent [Fintype J] (f : K⸨X⸩) (z) :
    Absolute σ z (laurent j f) ↔
      (z j = 0 → f.HasOrder 0) ∧ Summable (fun n => ‖σ (f.coeff n) * z j ^ n‖) := by
  rw [laurent, RingHom.comp_apply, absolute_rename]
  exact absolute_strand ..

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

module

public import OAI.NumberTheory.Langlands.LocalSat

/-!
# Factorization along strict maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]
variable {A B Z P : FB C}

namespace Mor

theorem StrictMono.seq {f : Mor A B} {g : Mor B Z} (hf : f.StrictMono) (hg : g.StrictMono) :
    (f ≫ₐ g).StrictMono :=
  fun d => (hf d).seq (hg d)

theorem StrictMono.of_seq {f : Mor A B} {g : Mor B Z} (h : (f ≫ₐ g).StrictMono) :
    f.StrictMono :=
  fun d => Monic.of_seq (g := (win d).map g) (h d)

theorem StrictMono.cancel {i : Mor A B} (hi : i.StrictMono) {f g : Mor Z A} :
    f ≫ₐ i = g ≫ₐ i ↔ f = g :=
  ⟨fun h => FB.ext fun d => (hi d).cancel.mp (congrArg ((win d).map) h), by rintro rfl; rfl⟩

theorem StrictEpi.seq {f : Mor A B} {g : Mor B Z} (hf : f.StrictEpi) (hg : g.StrictEpi) :
    (f ≫ₐ g).StrictEpi :=
  fun d => (hf d).seq (hg d)

theorem StrictEpi.of_seq {f : Mor A B} {g : Mor B Z} (h : (f ≫ₐ g).StrictEpi) :
    g.StrictEpi :=
  fun d => Epic.of_seq (f := (win d).map f) (h d)

theorem StrictEpi.cancel {p : Mor A B} (hp : p.StrictEpi) {f g : Mor B Z} :
    p ≫ₐ f = p ≫ₐ g ↔ f = g :=
  ⟨fun h => FB.ext fun d => (hp d).cancel.mp (congrArg ((win d).map) h), by rintro rfl; rfl⟩

theorem StrictMono.exists_lift {i : Mor A B} (hi : i.StrictMono) (f : Mor Z B)
    (hf : ∀ d, ((win d).map f).range ≤ ((win d).map i).range) :
    ∃ g, g ≫ₐ i = f := by
  let g d := (hi d).lift _ (hf d)
  have w d : g d ≫ₐ (win d).map i = (win d).map f := (hi d).lift_seq ..
  refine ⟨FB.mkMor g ?_, FB.ext w⟩
  intro d e h
  apply (hi d).cancel.mp
  rw [seq_assoc, w, seq_assoc, down_nat i, ← seq_assoc _ ((win e).map i), w, down_nat f]

theorem StrictEpi.exists_desc {p : Mor A B} (hp : p.StrictEpi) (f : Mor A Z)
    (hf : ∀ d, ((win d).map p).ker ≤ ((win d).map f).ker) :
    ∃ g, p ≫ₐ g = f := by
  let g d := (hp d).desc _ (hf d)
  have w d : (win d).map p ≫ₐ g d = (win d).map f := (hp d).seq_desc ..
  refine ⟨FB.mkMor g ?_, FB.ext w⟩
  intro d e h
  apply (hp e).cancel.mp
  rw [← seq_assoc, ← down_nat, seq_assoc, w, down_nat f, ← seq_assoc, w]

theorem StrictMono.isIso {i : Mor A B} (hi : i.StrictMono) (he : i.StrictEpi) :
    i.IsIso := by
  obtain ⟨g, hg⟩ := hi.exists_lift (aid _) fun d => by rw [(he d).range]; exact le_top
  exact ⟨g, hi.cancel.mp (by rw [seq_assoc, hg, seq_aid, aid_seq]), hg⟩

theorem IsIso.strictMono {f : Mor A B} (h : f.IsIso) : f.StrictMono :=
  fun d => ((win d).map_isIso h).monic

theorem IsIso.strictEpi {f : Mor A B} (h : f.IsIso) : f.StrictEpi :=
  fun d => ((win d).map_isIso h).epic

end Mor

namespace StrictShort

variable {i : Mor A B} {p : Mor B Z} (h : StrictShort i p)
include h

theorem mono : i.StrictMono := fun d => (h d).monic
theorem epi : p.StrictEpi := fun d => (h d).epic

theorem seq_eq_zero : i ≫ₐ p = 0 :=
  FB.ext fun d => (h d).exact.seq_eq_zero

theorem exists_lift (f : Mor P B) (hf : f ≫ₐ p = 0) : ∃ g, g ≫ₐ i = f :=
  h.mono.exists_lift f fun d => by
    rw [(h d).exact.range, Mor.range_le_ker_iff, ← AF.map_seq, hf, AF.map_zero]

theorem exists_desc (f : Mor B P) (hf : i ≫ₐ f = 0) : ∃ g, p ≫ₐ g = f :=
  h.epi.exists_desc f fun d => by
    rw [← (h d).exact.range, Mor.range_le_ker_iff, ← AF.map_seq, hf, AF.map_zero]

end StrictShort

namespace FB

open CategoryTheory.Langlands

/-- Central parameters are cancellable on formal bundles. -/
theorem seq_tau_cancel (t : ℝ) {f g : Mor A B} :
    f ≫ₐ tau t B = g ≫ₐ tau t B ↔ f = g := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  rcases le_total t 0 with ht|ht
  · simpa only [tau_nonpos ht, Mor.seq_aid] using h
  refine FB.ext fun d => ?_
  have k : d ≤ d + t := le_add_of_nonneg_right ht
  apply (monic_up B k).cancel.mp
  apply (epic_down A k).cancel.mp
  rw [← Mor.seq_assoc, down_nat, Mor.seq_assoc, down_up]
  rw [← Mor.seq_assoc _ ((win d).map g), down_nat, Mor.seq_assoc, down_up,
    add_sub_cancel_left]
  exact congrArg ((win _).map) h

theorem tau_seq_cancel (t : ℝ) {f g : Mor A B} :
    tau t A ≫ₐ f = tau t A ≫ₐ g ↔ f = g := by
  rw [tau_nat, tau_nat, seq_tau_cancel]

end FB

end OAI.NumberTheory.Langlands

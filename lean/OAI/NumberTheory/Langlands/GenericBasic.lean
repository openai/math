module

public import OAI.NumberTheory.Langlands.TauIso
public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.LocalStrict

/-!
# Localization and strict maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A B Z : FB C} {P Q : FG C}

@[simp] theorem gen_rep (P : FG C) : gen C (FG.rep P) = P := rfl
@[simp] theorem FG.rep_gen (B : FB C) : FG.rep (gen C B) = B := rfl

theorem gen_lift_monic {i : Mor P (gen C B)} (hi : i.Monic) :
    ∃ (A : FB C) (f : Mor A B) (e : IsoA (gen C A) P),
      f.StrictMono ∧ e.hom ≫ₐ i = (gen C).map f := by
  obtain ⟨A, _, f, _, h, k⟩ := gen_lift_cut i.range
  exact ⟨A, f, _, h.mono, h.gen.monic.iso_hom hi k⟩

theorem gen_lift_epic {p : Mor (gen C B) Q} (hp : p.Epic) :
    ∃ (Z : FB C) (f : Mor B Z) (e : IsoA (gen C Z) Q),
      f.StrictEpi ∧ (gen C).map f ≫ₐ e.hom = p := by
  obtain ⟨_, Z, _, f, h, k⟩ := gen_lift_cut p.ker
  exact ⟨Z, f, _, h.epi, h.gen.epic.iso_hom hp (h.gen.exact.range.symm.trans k)⟩

theorem gen_lift_short {i : Mor P (gen C B)} {p : Mor (gen C B) Q} (h : ShortExactA i p) :
    ∃ (A Z : FB C) (f : Mor A B) (g : Mor B Z)
      (e : IsoA (gen C A) P) (n : IsoA (gen C Z) Q),
      StrictShort f g ∧ e.hom ≫ₐ i = (gen C).map f ∧ (gen C).map g ≫ₐ n.hom = p := by
  obtain ⟨A, Z, f, g, w, k⟩ := gen_lift_cut i.range
  exact ⟨A, Z, f, g, _, _, w, w.gen.monic.iso_hom h.monic k,
    w.gen.epic.iso_hom h.epic (w.gen.exact.range.symm.trans (k.trans h.exact.range))⟩

theorem gen_roof (f : Mor (gen C A) (gen C B)) :
    ∃ (Z : FB C) (s : Mor Z A) (t : Mor Z B),
      ((gen C).map s).IsIso ∧ (gen C).map s ≫ₐ f = (gen C).map t := by
  have h : (bip.lift (aid _) f).Monic := Mor.Monic.of_seq (g := bip.fst) (by
    rw [bip.lift_fst]; exact (IsoA.refl _).hom_monic)
  obtain ⟨Z, i, e, _, hi⟩ := gen_lift_monic (B := bip A B) h
  refine ⟨Z, i ≫ₐ bip.fst, i ≫ₐ bip.snd, ?_⟩
  rw [AF.map_seq, AF.map_seq, ← hi]
  let l := e.hom ≫ₐ bip.lift (aid _) f
  change (l ≫ₐ bip.fst).IsIso ∧ (l ≫ₐ bip.fst) ≫ₐ f = l ≫ₐ bip.snd
  unfold l
  rw [Mor.seq_assoc, bip.lift_fst, Mor.seq_aid]
  exact ⟨e.hom_isIso, by simp⟩

theorem gen_coroof (f : Mor (gen C A) (gen C B)) :
    ∃ (Z : FB C) (s : Mor A Z) (t : Mor B Z),
      ((gen C).map t).IsIso ∧ f ≫ₐ (gen C).map t = (gen C).map s := by
  have h : (bip.desc f (aid _)).Epic := Mor.Epic.of_seq (f := bip.inr) (by
    rw [bip.inr_desc]; exact (IsoA.refl _).hom_epic)
  obtain ⟨Z, p, e, _, hp⟩ := gen_lift_epic (B := bip A B) h
  refine ⟨Z, bip.inl ≫ₐ p, bip.inr ≫ₐ p, ?_⟩
  rw [AF.map_seq, AF.map_seq, e.seq_hom_eq_iff.mp hp]
  let l := bip.desc f (aid _) ≫ₐ e.inv
  change (bip.inr ≫ₐ l).IsIso ∧ f ≫ₐ bip.inr ≫ₐ l = bip.inl ≫ₐ l
  unfold l
  rw [bip.inr_desc_seq, bip.inl_desc_seq, Mor.aid_seq]
  exact ⟨e.inv_isIso, rfl⟩

theorem gen_monic_iff {i : Mor A B} :
    ((gen C).map i).Monic ↔ ∀ {Z} (f : Mor Z A), f ≫ₐ i = 0 → f = 0 := by
  constructor
  · exact fun hi _ f h => gen_faithful (hi.cancel.mp (by
      rw [← AF.map_seq, h, AF.map_zero, AF.map_zero, Mor.zero_seq]))
  · intro h
    obtain ⟨_, _, f, _, _, k⟩ := gen_lift_cut ((gen C).map i).ker
    have hz : f = 0 := h f (gen_faithful <| by
      rw [AF.map_seq, AF.map_zero, ← Mor.range_le_ker_iff]; exact k.le)
    rw [Mor.monic_iff_ker, ← k, hz, AF.map_zero, Mor.range_zero]

theorem gen_epic_iff {p : Mor A B} :
    ((gen C).map p).Epic ↔ ∀ {Z} (f : Mor B Z), p ≫ₐ f = 0 → f = 0 := by
  constructor
  · exact fun hp _ f h => gen_faithful (hp.cancel.mp (by
      rw [← AF.map_seq, h, AF.map_zero, AF.map_zero, Mor.seq_zero]))
  · intro h
    obtain ⟨_, _, _, f, w, k⟩ := gen_lift_cut ((gen C).map p).range
    rw [w.gen.exact.range] at k
    have hz : f = 0 := h f (gen_faithful <| by
      rw [AF.map_seq, AF.map_zero, ← Mor.range_le_ker_iff]; exact k.ge)
    rw [Mor.epic_iff_range, ← k, hz, AF.map_zero, Mor.ker_zero]

theorem gen_tau_isIso (t : ℝ) (A : FB C) : ((gen C).map (tau t A)).IsIso :=
  (gen_monic_iff.mpr fun _ h => (FB.seq_tau_cancel t).mp (h.trans (Mor.zero_seq ..).symm)).isIso
  (gen_epic_iff.mpr fun _ h => (FB.tau_seq_cancel t).mp (h.trans (Mor.seq_zero ..).symm))

theorem Mor.StrictMono.gen_range_factor {i : Mor A B} (hi : i.StrictMono) (f : Mor Z B) :
    ((Langlands.gen C).map f).range ≤ ((Langlands.gen C).map i).range ↔ ∃ g, g ≫ₐ i = f := by
  constructor
  · intro h
    refine hi.short.exists_lift f (gen_faithful ?_)
    rw [AF.map_seq, AF.map_zero, ← Mor.range_le_ker_iff, ← hi.short.gen.exact.range]
    exact h
  · rintro ⟨g, rfl⟩
    rw [AF.map_seq]
    exact Mor.range_seq_le ..

theorem Mor.StrictEpi.gen_ker_factor {p : Mor A B} (hp : p.StrictEpi) (f : Mor A Z) :
    ((Langlands.gen C).map p).ker ≤ ((Langlands.gen C).map f).ker ↔ ∃ g, p ≫ₐ g = f := by
  constructor
  · intro h
    refine hp.short.exists_desc f (gen_faithful ?_)
    rw [AF.map_seq, AF.map_zero, ← Mor.range_le_ker_iff, hp.short.gen.exact.range]
    exact h
  · rintro ⟨g, rfl⟩
    rw [AF.map_seq]
    exact Mor.ker_le_seq ..

theorem Mor.StrictMono.gen_range_iff {i : Mor A B} (hi : i.StrictMono) (f : Mor Z B) :
    ((Langlands.gen C).map f).range ≤ ((Langlands.gen C).map i).range ↔
      ∀ d, ((win d).map f).range ≤ ((win d).map i).range := by
  rw [hi.gen_range_factor]
  refine ⟨?_, hi.exists_lift f⟩
  rintro ⟨g, rfl⟩ d
  rw [AF.map_seq]
  exact Mor.range_seq_le ..

theorem Mor.StrictEpi.gen_ker_iff {p : Mor A B} (hp : p.StrictEpi) (f : Mor A Z) :
    ((Langlands.gen C).map p).ker ≤ ((Langlands.gen C).map f).ker ↔
      ∀ d, ((win d).map p).ker ≤ ((win d).map f).ker := by
  rw [hp.gen_ker_factor]
  refine ⟨?_, hp.exists_desc f⟩
  rintro ⟨g, rfl⟩ d
  rw [AF.map_seq]
  exact Mor.ker_le_seq ..

theorem strictShort_of_gen {i : Mor A B} {p : Mor B Z}
    (hi : i.StrictMono) (hp : p.StrictEpi)
    (hex : ExactA ((gen C).map i) ((gen C).map p)) :
    StrictShort i p := by
  intro d
  refine ⟨hi d, ?_, hp d⟩
  have w := hi.short
  have eq := hex.range.symm.trans w.gen.exact.range
  have eqd := le_antisymm ((hp.gen_ker_iff _).mp eq.le d) ((w.epi.gen_ker_iff _).mp eq.ge d)
  have k := (w d).exact.range.trans eqd.symm
  intro y
  change y ∈ ((win d).map p).ker ↔ y ∈ ((win d).map i).range
  rw [k]


theorem gen_tau_nat (t : ℝ) (f : Mor (gen C A) (gen C B)) :
    (gen C).map (tau t A) ≫ₐ f = f ≫ₐ (gen C).map (tau t B) := by
  obtain ⟨_, s, g, hs, k⟩ := gen_roof f
  apply hs.cancel_left.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, ← tau_nat, AF.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc _ f, k, ← AF.map_seq, tau_nat, AF.map_seq]

instance : Tau (FG C) where
  tau t X := (gen C).map (tau t (FG.rep X))
  tau_nonpos ht X := congrArg (gen C).map (tau_nonpos ht (FG.rep X))
  tau_add hs ht X :=
    (congrArg (gen C).map (tau_add hs ht (FG.rep X))).trans ((gen C).map_seq ..)
  tau_nat t {X Y} f := gen_tau_nat (A := FG.rep X) (B := FG.rep Y) t f

instance : TauInvertible (FG C) where
  tau_isIso t X := gen_tau_isIso t (FG.rep X)

@[simp] theorem gen_tau (t : ℝ) (A : FB C) :
    (gen C).map (tau t A) = tau t (gen C A) := rfl

end OAI.NumberTheory.Langlands

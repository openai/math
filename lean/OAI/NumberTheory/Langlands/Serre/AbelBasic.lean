module

public import OAI.NumberTheory.Langlands.Serre.Weak
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Serre quotient API

The Serre quotient inverts precisely the weak isomorphisms. Subobjects (and hence short exact
sequences) lift. By applying the lifting property dually one expects also left roofs; we include
their construction.
-/

public section

namespace OAI.NumberTheory.Langlands.Serre

open scoped Ac

variable {C : Ac} [Abel C] {S : Serre C} {X Y : C}

section

variable {D : Ac} [Abel D] {F : AF C D} (h : F.Exact)

include h

theorem map_monic (f : Mor X Y) : (F.map f).Monic ↔ IsZeroA (F f.ker.obj) := by
  rw [(h.map_exact f.exact_ker).monic_iff]
  refine ⟨fun e => ?_, fun hz => hz.eq_from _⟩
  exact (h.map_monic f.ker.incl_monic).cancel.mp (by simp [e])

theorem map_epic (f : Mor X Y) : (F.map f).Epic ↔ IsZeroA (F f.range.quot) := by
  rw [(h.map_exact f.exact_range).epic_iff]
  refine ⟨fun e => ?_, fun hz => hz.eq_to _⟩
  exact (h.map_epic f.range.proj_epic).cancel.mp (by simp [e])

theorem map_eq_zero (f : Mor X Y) : F.map f = 0 ↔ IsZeroA (F f.range.obj) := by
  constructor
  · intro e
    apply (h.map_monic f.range.incl_monic).cancel.mp
    apply (h.map_epic f.factor_epic).cancel.mp
    rw [Mor.aid_seq, Mor.zero_seq, Mor.seq_zero, ← F.map_seq, f.factor_incl, e]
  · intro hz
    rw [← f.factor_incl, F.map_seq, hz.eq_from (F.map f.range.incl), Mor.seq_zero]

end

namespace Quo

variable (Q : S.Quo)

theorem null_iff_isZero (X : C) : S.null X ↔ IsZeroA (Q.F X) := Q.null_iff X

theorem map_monic_iff (f : Mor X Y) :
    (Q.F.map f).Monic ↔ S.null f.ker.obj :=
  (map_monic Q.exact f).trans (Q.null_iff_isZero _).symm

theorem map_epic_iff (f : Mor X Y) :
    (Q.F.map f).Epic ↔ S.null f.range.quot :=
  (map_epic Q.exact f).trans (Q.null_iff_isZero _).symm

theorem map_isIso_iff (f : Mor X Y) :
    (Q.F.map f).IsIso ↔ S.Weak f := by
  rw [Mor.isIso_iff, Q.map_monic_iff, Q.map_epic_iff]
  rfl

theorem map_isIso {f : Mor X Y} (w : S.Weak f) : (Q.F.map f).IsIso :=
  (Q.map_isIso_iff _).mpr w

theorem map_eq_zero_iff (f : Mor X Y) :
    Q.F.map f = 0 ↔ S.null f.range.obj :=
  (map_eq_zero Q.exact f).trans (Q.null_iff_isZero _).symm

theorem right_roof (g : Mor (Q.F X) (Q.F Y)) :
    ∃ (A : C) (s : Mor A X) (f : Mor A Y),
      S.Weak s ∧ Q.F.map s ≫ₐ g = Q.F.map f := by
  obtain ⟨A, s, f, hs, h⟩ := Q.roof' g
  exact ⟨A, s, f, (Q.map_isIso_iff s).mp (Mor.isIso_iff.mpr hs), h⟩

theorem sub_surj : Function.Surjective (Q.F.sub (X := X)) := by
  intro A
  obtain ⟨_, _, f, w, h⟩ := Q.right_roof (X := Q.repr A.obj) A.incl
  refine ⟨f.range, ?_⟩
  rw [Q.exact.sub_range, ← h, (Q.map_isIso w).epic.range_seq]
  exact A.range_incl

/-- Lift a short exact sequence through the quotient, fixing the middle term. -/
theorem lift_short {A B : Q.cat} {f : Mor A (Q.F X)} {g : Mor (Q.F X) B}
    (e : ShortExactA f g) :
    ∃ (U : Sb X) (a : IsoA (Q.F U.obj) A) (b : IsoA (Q.F U.quot) B),
      a.hom ≫ₐ f = Q.F.map U.incl ∧ Q.F.map U.proj ≫ₐ b.hom = g := by
  obtain ⟨U, h⟩ := Q.sub_surj f.range
  have e' := Q.exact U.short
  change (Q.F.map U.incl).range = f.range at h
  refine ⟨U, e'.monic.iso e.monic h, e'.epic.iso e.epic
    (by rw [← e'.exact.range, ← e.exact.range, h]), ?_, ?_⟩
  · simp
  · simp

open bip

theorem left_roof (g : Mor (Q.F X) (Q.F Y)) :
    ∃ (A : C) (s : Mor Y A) (f : Mor X A),
      S.Weak s ∧ g ≫ₐ Q.F.map s = Q.F.map f := by
  let p : Mor (Q.F (bip X Y)) (Q.F Y) := bip.desc g (aid _)
  have hp₁ : Q.F.map (inl : Mor X (bip X Y)) ≫ₐ p = g := inl_desc _ _
  have hp₂ : Q.F.map (inr : Mor Y (bip X Y)) ≫ₐ p = aid _ := inr_desc _ _
  have ep := Mor.Epic.of_seq (hp₂.symm ▸ (Mor.IsIso.aid _).epic)
  obtain ⟨U, _, b, _, hb⟩ := Q.lift_short ⟨p.ker.incl_monic, p.exact_ker, ep⟩
  refine ⟨_, inr ≫ₐ U.proj, inl ≫ₐ U.proj, (Q.map_isIso_iff _).mp ?_, ?_⟩
  · apply Mor.IsIso.of_seq_left _ b.hom_isIso
    rw [AF.map_seq, Mor.seq_assoc, hb, hp₂]
    exact Mor.IsIso.aid _
  · apply b.hom_monic.cancel.mp
    simp [hb, hp₁, hp₂]

end Quo

end OAI.NumberTheory.Langlands.Serre

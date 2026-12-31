module

public import OAI.NumberTheory.Langlands.Serre.AbelBasic
public import OAI.NumberTheory.Langlands.SerreFractions

/-!
# Universal property of a Serre quotient

The Serre quotient is a localization inverting weak isomorphisms. Descending along the quotient
preserves right/left/exactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Serre

open scoped Ac

variable {C D : Ac} [Abel C] {S : Serre C}

theorem inverts [Abel D] {F : AF C D} (e : F.Exact)
    (h : ∀ X, S.null X → IsZeroA (F X)) :
    F.Inverts S.Weak := by
  intro X Y s w
  rw [Mor.isIso_iff, map_monic e, map_epic e]
  exact ⟨h _ w.1, h _ w.2⟩

namespace Quo

variable (Q : S.Quo)

theorem cancel {X Y : C} {f g : Mor X Y} (h : Q.F.map f = Q.F.map g) :
    ∃ (A : C) (s : Mor A X), S.Weak s ∧ s ≫ₐ f = s ≫ₐ g := by
  have e := Q.exact.map_exact (f - g).exact_ker
  refine ⟨_, (f-g).ker.incl, (Q.map_isIso_iff _).mp ?_, ?_⟩
  · exact (Q.exact.map_monic (f-g).ker.incl_monic).isIso (e.epic_iff.mpr (by simp [h]))
  · rw [← sub_eq_zero, ← Mor.seq_sub, Mor.ker_incl_seq]

theorem rightFrac : Q.data.RightFrac S.Weak where
  inverts := fun _ _ _ => Q.map_isIso
  roof := Q.right_roof
  cancel := Q.cancel

section

variable [Abel D] (H : AF Q.cat D)

theorem rightExact_iff : H.RightExact ↔ (Q.F.seq H).RightExact := by
  refine ⟨Q.exact.rightExact.seq, fun h => AF.rightExact_iff.mpr ?_⟩
  intro A X B f g e
  obtain ⟨U, a, b, ha, hb⟩ := Q.lift_short (X := Q.repr X) e
  obtain ⟨e', ep⟩ := AF.rightExact_iff.mp h U.short
  rw [AF.seq_map, AF.seq_map, ← ha, H.map_seq] at e'
  rw [← hb, H.map_seq]
  exact ⟨(ExactA.seq_mono (H.map_isIso b.hom_isIso).monic).mpr
    ((ExactA.epi_seq (H.map_isIso a.hom_isIso).epic).mp e'),
    ep.seq (H.map_isIso b.hom_isIso).epic⟩

theorem leftExact_iff : H.LeftExact ↔ (Q.F.seq H).LeftExact := by
  refine ⟨Q.exact.leftExact.seq, fun h => AF.leftExact_iff.mpr ?_⟩
  intro A X B f g e
  obtain ⟨U, a, b, ha, hb⟩ := Q.lift_short (X := Q.repr X) e
  obtain ⟨e', hm⟩ := AF.leftExact_iff.mp h U.short
  rw [a.hom_seq_eq_iff] at ha
  rw [ha, ← hb, H.map_seq, H.map_seq]
  exact ⟨(ExactA.seq_mono (H.map_isIso b.hom_isIso).monic).mpr
    ((ExactA.epi_seq (H.map_isIso a.inv_isIso).epic).mpr e'),
    (H.map_isIso a.inv_isIso).monic.seq hm⟩

theorem exact_iff : H.Exact ↔ (Q.F.seq H).Exact := by
  simp only [AF.exact_iff_left_right, Q.leftExact_iff, Q.rightExact_iff]

end

variable (G : AF C D) (hG : G.Inverts S.Weak)

/-- Descend an additive functor. -/
@[instance_reducible] def desc : AF Q.cat D := Q.rightFrac.desc G hG

theorem desc_map {X Y : C} (f : Mor X Y) :
    (Q.desc G hG).map (Q.F.map f) = G.map f := Q.rightFrac.desc_map G hG f

theorem seq_desc : Q.F.seq (Q.desc G hG) = G := by
  let H := Q.F.seq (Q.desc G hG)
  have : @H.map = @G.map := by funext _ _ f; exact Q.desc_map G hG f
  change AF.mk G.obj (@H.map) H.map_aid H.map_seq H.map_add =
    AF.mk G.obj (@G.map) G.map_aid G.map_seq G.map_add
  congr 1

variable [Abel D]

theorem desc_rightExact (h : G.RightExact) : (Q.desc G hG).RightExact := by
  rwa [Q.rightExact_iff, Q.seq_desc]

theorem desc_leftExact (h : G.LeftExact) : (Q.desc G hG).LeftExact := by
  rwa [Q.leftExact_iff, Q.seq_desc]

theorem desc_exact (h : G.Exact) : (Q.desc G hG).Exact := by
  rwa [Q.exact_iff, Q.seq_desc]

end Quo

end OAI.NumberTheory.Langlands.Serre

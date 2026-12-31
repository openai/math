module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Scoreboard
public import OAI.NumberTheory.Langlands.AFExact

/-! Bicartesian square. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Abel D]

variable {O X Y Z : C}

def Diamond (a : Mor O X) (b : Mor O Y) (c : Mor X Z) (d : Mor Y Z) :=
  ShortExactA (bip.lift a b) (bip.desc c (-d))

namespace Diamond

variable {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {d : Mor Y Z}

omit [Abel C] in
lemma map_iff (F : AF C D) :
    Diamond (F.map a) (F.map b) (F.map c) (F.map d) ↔
    ShortExactA (F.map (bip.lift a b)) (F.map (bip.desc c (-d))) := by
  rw [Diamond, ← F.bipIso_lift, ← F.map_neg, ← F.bipIso_desc]
  constructor
  · intro h
    exact h.of_iso (.refl _) (F.bipIso X Y).symm (.refl _) (by simp) (by simp)
  · intro h
    exact h.of_iso (.refl _) (F.bipIso X Y) (.refl _) (by simp) (by simp)

lemma map (h : Diamond a b c d) {F : AF C D} (e : F.Exact) :
    Diamond (F.map a) (F.map b) (F.map c) (F.map d) :=
  (map_iff F).mpr (e h)

lemma of_map {F : AF C D} (faith : F.Faithful)
    (h : Diamond (F.map a) (F.map b) (F.map c) (F.map d)) :
    Diamond a b c d :=
  faith.of_map_shortExact ((map_iff F).mp h)

structure Elements (a : Mor O X) (b : Mor O Y) (c : Mor X Z) (d : Mor Y Z) : Prop where
  joint (t : El O) : a t = 0 → b t = 0 → t = 0
  kernel (x : El X) (y : El Y) : c x = d y ↔ ∃ t, a t = x ∧ b t = y
  cover (z : El Z) : ∃ x y, c x - d y = z

lemma elements : Diamond a b c d ↔ Elements a b c d := by
  have formula (x y) : bip.desc c (-d) (bip.pair x y) = c x - d y := by
    simp [bip.desc_apply, sub_eq_add_neg]
  constructor
  · rintro ⟨m,e,s⟩
    refine ⟨fun t ha hb => m (by simp [bip.lift_apply, ha,hb]), fun x y => ?_, fun z => ?_⟩
    · simpa [formula, bip.lift_apply, sub_eq_zero] using e (bip.pair x y)
    · obtain ⟨v, rfl⟩ := s z
      exact ⟨_,_, by rw [← formula, bip.pair_eta]⟩
  · intro h
    refine ⟨?_, fun v => ?_, fun z => ?_⟩
    · intro x y k
      rw [bip.lift_apply, bip.lift_apply, bip.pair_inj] at k
      exact sub_eq_zero.mp (h.joint _ (by simp [k.1]) (by simp [k.2]))
    · rw [← bip.pair_eta v]
      simp only [bip.pair_inj, formula, sub_eq_zero, h.kernel, bip.lift_apply]
    · obtain ⟨x,y,rfl⟩ := h.cover z
      exact ⟨_, formula x y⟩

lemma replace (h : Diamond a b c d) {Y' Z' : C} (j : IsoA Y Y') (k : IsoA Z Z') :
    Diamond a (b ≫ₐ j.hom) (c ≫ₐ k.hom) (j.inv ≫ₐ d ≫ₐ k.hom) := by
  rw [elements] at *
  refine ⟨fun t ha hb => h.joint _ ha ?_, fun x y => ?_, fun z => ?_⟩
  · apply j.hom_monic
    simpa using hb
  · obtain ⟨y,rfl⟩ := j.hom_epic y
    simp [j.hom_monic.eq_iff, k.hom_monic.eq_iff, h.kernel]
  · obtain ⟨z,rfl⟩ := k.hom_epic z
    obtain ⟨x,y,rfl⟩ := h.cover z
    exact ⟨x,j.hom y, by simp⟩

end Diamond
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
import OAI.NumberTheory.Langlands.GeoOne

/-!
# Making change on an anchored plaque
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

open Set

open MGL Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  [HaveLocale] (s : S.FanMap) (l : S.Scope p)

/-- Every synthetic-label observation witnessing a small unary plaque,
of level fixed here, is the coin of some fan map. -/
lemma covers {U : letI := (l.setting Unit).action; Set (l.setting Unit).plaques.Stone}
    (hu : IsClopen U) (fu : Plaques.Fixed (l.roster Unit).JBox U)
    (small :
      letI := (l.setting Unit).action
      (l.setting Unit).plaques.diagram ⁻¹' U ∈ (l.setting Unit).plaques.small) :
    ∃ t : S.FanMap, t.coin l = U := by
  let := l.action
  let := (l.setting Unit).action
  let T : Set (AutoSpace S.n F) :=
    {x | (l.setting Unit).plaques.diagram (fun _ => x) ∈ U}
  have e (d : (l.setting Unit).D) :
      (l.setting Unit).plaques.diagram d ∈ U ↔ d () ∈ T := by
    change _ ↔ (l.setting Unit).plaques.diagram (fun _ => d ()) ∈ U
    rfl
  have hs : S.UnramSmall T := by
    rw [← l.smallUnram_iff]
    constructor
    · exact l.geometry_OK.one_small.mp small
    · intro j hj
      ext x
      have j' : (fun _ => j) ∈ (l.roster Unit).JBox :=
        (l.roster Unit).mem_JBox.mpr fun _ => hj
      have h := Set.ext_iff.mp (fu _ j') ((l.setting Unit).plaques.diagram (fun _ => x))
      rw [mem_preimage, ← (l.setting Unit).plaques.diagram_smul] at h
      exact h
  obtain ⟨t, ht⟩ := exists_of_unram l hs
  exact ⟨t, (t.ext_coin l hu fun d => by rw [ht]; exact e d).symm⟩

lemma coin_eq_iff (t : S.FanMap) :
    s.coin l = t.coin l ↔ s.land = t.land := by
  rw [Set.Subset.antisymm_iff, coin_subset_iff, coin_subset_iff]
  exact Set.Subset.antisymm_iff.symm

/-- Every such coin within the map is represented by a sub-map (with inherited frame). -/
lemma «change» {U}
    (hu : IsClopen U) (fu : Plaques.Fixed (l.roster Unit).JBox U)
    (sub : U ⊆ s.coin l) :
    ∃ t : S.FanMap, t.Sub s ∧ t.coin l = U := by
  let := (l.setting Unit).action
  obtain ⟨t, rfl⟩ := covers l hu fu
    ((l.setting Unit).plaques.mono
      ((l.setting Unit).plaques.diagram_preimage_mem hu)
      (s.small_panel l) (by rw [← diagram_preimage_coin]; exact preimage_mono sub))
  obtain ⟨r, i, e⟩ := s.cut l (t.land_unram l)
  exact ⟨r, i, (r.coin_eq_iff l t).mpr (e.trans
    (inter_eq_self_of_subset_right ((t.coin_subset_iff l s).mp sub)))⟩

section Frame
omit [HaveLocale]

lemma mem_land {x} : x ∈ s.land ↔
    ∃ y ∈ s.front, ∃ j ∈ S.b, j⁻¹ • y = x := by
  constructor
  · rintro h
    obtain ⟨i, ⟨g, j⟩, ⟨hg, hj⟩, rfl⟩ := mem_iUnion.mp h
    exact ⟨_, mem_iUnion.mpr ⟨i, g, hg, rfl⟩, j, hj, by simp [Offset.tube, mul_smul]⟩
  · rintro ⟨y, hy, j, hj, rfl⟩
    obtain ⟨i, g, hg, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i, ⟨g, j⟩, ⟨hg, hj⟩, by simp [Offset.tube, mul_smul]⟩

lemma front_subset : s.front ⊆ s.land := fun x hx =>
  s.mem_land.mpr ⟨x, hx, 1, Subgroup.one_mem _, by simp⟩

lemma reads_front {x y j} (hx : x ∈ s.front) (hy : y ∈ s.front)
    (hj : j ∈ S.b) (eq : j⁻¹ • y = x) : j = 1 := by
  obtain ⟨i, g, hg, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨k, h, hh, rfl⟩ := mem_iUnion.mp hy
  have h1 : (1 : MGL S.n (Adele F)) ∈ S.b := Subgroup.one_mem _
  have e : Offset.tube (s.base k) (h, j) = Offset.tube (s.base i) (g, 1) := by
    simpa [Offset.tube, mul_smul] using eq
  have : i = k :=
    Classical.byContradiction fun ne => disjoint_left.mp (s.apart ne)
      ⟨(g, 1), ⟨hg, h1⟩, rfl⟩ ⟨(h, j), ⟨hh, hj⟩, e⟩
  subst k
  exact congrArg Prod.snd (s.reads i ⟨subset_closure hh, hj⟩ ⟨subset_closure hg, h1⟩ e)

variable {s} {t r : S.FanMap}

/-- Subplaques inherit their framing completely from their support. -/
lemma Sub.front_eq (i : t.Sub s) :
    t.front = s.front ∩ t.land := by
  refine Subset.antisymm (fun _ hx => ⟨i hx, t.front_subset hx⟩) ?_
  rintro x ⟨hx, ht⟩
  obtain ⟨y, hy, j, hj, e⟩ := t.mem_land.mp ht
  obtain rfl := s.reads_front hx (i hy) hj e
  rwa [← e, inv_one, one_smul]

lemma Sub.sub_of_land_subset (i : t.Sub s) (b : r.Sub s) (e : t.land ⊆ r.land) :
    t.Sub r := by
  unfold Sub
  rw [i.front_eq, b.front_eq]
  exact inter_subset_inter_right _ e

end Frame

variable {s l} {t r : S.FanMap}

lemma Sub.sub_of_coin_subset (i : t.Sub s) (b : r.Sub s)
    (e : t.coin l ⊆ r.coin l) :
    t.Sub r :=
  i.sub_of_land_subset b ((t.coin_subset_iff l r).mp e)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

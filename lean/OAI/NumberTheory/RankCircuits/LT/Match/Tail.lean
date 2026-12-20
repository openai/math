module
public import OAI.NumberTheory.RankCircuits.LT.Match.Hush

/-! The away spherical tail. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

local notation "bK" => Ade.placeG K

namespace Side
variable (P : Side m K)

def outer : Set (Place K) :=
  Key.loc '' {j | j ≠ P.e}

lemma loc_outer {j} (h : j ≠ P.e) : j.loc ∈ P.outer := ⟨j,h,rfl⟩

lemma outer_away : P.outer ⊆ P.e.away := by
  rintro _ ⟨j,h,rfl⟩ e
  exact h (Key.loc_inj e)

lemma outer_fin : P.outer ⊆ finPlaces K := by
  rintro _ ⟨j,_,rfl⟩
  exact fin_key j rfl

lemma bad_outer : Disjoint (badPlaces K S) P.outer := by
  apply Set.disjoint_right.mpr
  rintro _ ⟨j,_,rfl⟩
  exact Set.disjoint_right.mp j.bad rfl

lemma away_parts : badPlaces K S ∪ P.outer ⊆ P.e.away :=
  Set.union_subset (P.e.sub_away P.e.bad) P.outer_away

lemma fin_parts : {P.e.loc} ∪ (badPlaces K S ∪ P.outer) = finPlaces K := by
  refine Set.Subset.antisymm (Set.union_subset (fin_key _)
    (Set.union_subset fin_bad P.outer_fin)) ?_
  intro v hv
  rcases fin_cases S hv with b|⟨j,rfl⟩
  · exact Or.inr (Or.inl b)
  by_cases h : j = P.e
  · subst j; exact Or.inl rfl
  · exact Or.inr (Or.inr (P.loc_outer h))

def tail : Parcel K := (bK).pad P.outer

lemma singleton (j : Key K S) : (bK).pad {j.loc} = j.v.eK :=
  (bK).pad_singleton _

lemma tail_self : star P.tail = P.tail := (bK).pad_star _

lemma tail_idem : P.tail * P.tail = P.tail := ((bK).avg_pad _).idem

lemma tail_local : P.tail.Local P.outer := (bK).pad_within _

lemma tail_quiet : Quiet S P.tail := by
  intro A h
  apply (bK).pad_commute_of_singleton
  rintro _ ⟨j,_,rfl⟩
  rw [singleton]
  exact (h.quiet (.fin .ball j)).symm

lemma tail_ball {j} (h : j ≠ P.e) : j.v.eK * P.tail = P.tail := by
  rw [← singleton,tail, ← (bK).pad_union, Set.union_eq_self_of_subset_left
    (Set.singleton_subset_iff.mpr (P.loc_outer h))]

lemma tail_note {f} {l : Line K S} (a : Plays f l) : Note f P.tail 1 := by
  refine Note.played a.cont ((bK).pad_induct (P:=fun A => A.act f = f)
    (one_act a.cont) ?_ ?_ ?_)
  · rintro _ ⟨j,_,rfl⟩
    rw [singleton]
    exact (a.sphere j).play
  · intro x y hx hy
    rw [mul_act _ _ a.cont, hy, hx]
  · intro u A t e
    funext g
    exact tendsto_nhds_unique_of_eventuallyEq
      (t _ (a.cont.comp (continuous_const.mul continuous_id)))
      tendsto_const_nhds (.of_forall fun i => congrFun (e i) g)


abbrev Routes (m : Score E S) := {j : Key E S // j ≠ m.esc}

def pick (j : Routes m) : Place K := (P.dest j.1).loc

def clip (s : Finset (Routes m)) : Parcel K :=
  (bK).pad (P.pick '' (s : Set _))

lemma clip_empty : P.clip ∅ = 1 := by simp [clip]

lemma clip_insert (s : Finset (Routes m)) (j : Routes m) :
    P.clip (insert j s) = (P.dest j.1).v.eK * P.clip s := by
  rw [clip, clip, Finset.coe_insert, Set.image_insert_eq,
      ← Set.singleton_union, (bK).pad_union]
  unfold pick
  rw [singleton]

lemma clip_limit (onto : Function.Surjective P.dest) :
    Converges atTop P.clip P.tail := by
  apply (bK).converges_pad
  intro v
  by_cases h : v ∈ P.outer
  · obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨k,rfl⟩ := onto j
    let i : Routes m := ⟨k,fun e => hj (congrArg _ e)⟩
    exact (eventually_finset_mem_atTop i).mono fun _ hi =>
      iff_of_true ⟨i,hi,rfl⟩ (P.loc_outer hj)
  · refine .of_forall fun _ => iff_of_false ?_ h
    rintro ⟨j,_,rfl⟩
    exact h (P.loc_outer (mt P.only j.2))

end Side

end OAI.NumberTheory.RankCircuits.LT.Match

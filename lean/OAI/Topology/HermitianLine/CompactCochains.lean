import OAI.Topology.HermitianLine.Extension

/-!
Compactly supported cochains built from real functions, phases and germs of local frames.
-/

/-! Compact supports cohomology in degrees 0, 1, 2. -/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : X → Y} {g : Y → Z}

/- Some line lemmas for embedding. -/
namespace Line

theorem pull_at_iff (hf : IsEmbedding f) (L : Line Y) (u : Y → Circle) (x : X) :
    (L.pull f).SectionAt (u ∘ f) x ↔ L.SectionWithinAt u (range f) (f x) := by
  rw [SectionAt, (L.pull_within f univ x).sectionWithinAt_iff_ratio, continuousWithinAt_univ,
      within_iff]
  unfold ContinuousAt ContinuousWithinAt
  rw [← hf.map_nhds_eq, tendsto_map'_iff]
  rfl

theorem pull_has_iff (hf : IsEmbedding f) (L : Line Y) (u : Y → Circle) :
    (L.pull f).IsSection (u ∘ f) ↔ L.SectionOn u (range f) := by
  simp only [IsSection, pull_at_iff hf, SectionOn, forall_mem_range]

theorem pull_eq_iff (hf : IsEmbedding f) (L M : Line Y) :
    L.pull f = M.pull f ↔ L.EqOn M (range f) := by
  rw [eqOn_iff, ← pull_has_iff hf, pull_div hf.continuous, has_iff_eq]
  change _ ↔ 1 = _
  rw [eq_comm (a := 1), div_eq_one]

theorem pull_zero_iff (hf : IsOpenEmbedding f) (L : Line Y) (x : X) :
    (L.pull f).val x = 1 ↔ L.val (f x) = 1 := by
  rw [← view_univ, ← view_univ L]
  rw [eq_comm, eq_comm (a := view univ (f x) L)]
  change (L.pull f).SectionAt ((1 : Y → Circle) ∘ f) x ↔ L.SectionAt 1 (f x)
  rw [pull_at_iff hf.isEmbedding]
  exact ⟨fun h => h.at_of_mem (hf.isOpen_range.mem_nhds (mem_range_self x)),
    fun h => h.within _⟩

theorem locallyTrivialOn_range (hf : IsEmbedding f) (L : Line Y)
    (h : (L.pull f).LocallyTrivial) : L.LocallyTrivialOn (range f) := by
  rintro _ ⟨x, rfl⟩
  have : Nonempty X := ⟨x⟩
  let r := invFun f
  have he : Set.EqOn (f ∘ r) id (range f) :=
    fun _ hy => invFun_eq hy
  have cr := hf.continuousOn_iff.mpr (continuousOn_id.congr he)
  have b := Line.LocallyTrivialOn.pull h cr (mapsTo_univ ..)
  have e : ((L.pull f).pull r).EqOn L (range f) := by
    refine (L.pull_comp_on f cr).symm.trans ?_
    simpa only [pull_id] using L.pull_congr he
  exact b.matched e (f x) ⟨x, rfl⟩

theorem eqOn_of_val {s : Set X} {L M : Line X}
    (h : ∀ x ∈ s, L.val x = M.val x) : L.EqOn M s :=
  fun x hx => congrArg (restrictGerm _ _) (h x hx)

theorem val_of_eqOn {s : Set X} {L M : Line X} {x : X}
    (h : L.EqOn M s) (hx : s ∈ 𝓝 x) : L.val x = M.val x := by
  rw [← view_univ, ← view_univ M]
  exact (L.at_repr x).symm.trans
    (((L.within_repr s x).matched h (mem_of_mem_nhds hx)).at_of_mem hx)

theorem pull_val_zero (hf : Continuous f) (L : Line Y) (x : X)
    (h : L.val (f x) = 1) : (L.pull f).val x = 1 := by
  rw [← view_univ]
  have atL : L.SectionAt 1 (f x) := by
    rw [SectionAt, SectionWithinAt, view_univ, h, map_one]
  exact (atL.pullAt hf.continuousAt).symm

/-- Compact support predicate. -/
def CompactlySupported (L : Line X) : Prop :=
  ∀ᶠ x in cocompact X, L.val x = 1

theorem CompactlySupported.of_compact {k : Set X} {L : Line X} [T2Space X]
    (hk : IsCompact k) (h : L.EqOn 1 kᶜ) : L.CompactlySupported :=
  (eventually_mem_set.mpr hk.compl_mem_cocompact).mono
    (fun _ hx => val_of_eqOn h (hk.isClosed.isOpen_compl.mem_nhds hx))

theorem CompactlySupported.compact {L : Line X} (h : L.CompactlySupported) :
    ∃ k : Set X, IsCompact k ∧ L.EqOn 1 kᶜ := by
  obtain ⟨k, hk, hs⟩ := mem_cocompact.mp h
  exact ⟨k, hk, eqOn_of_val fun _ hx => hs hx⟩

end Line

namespace Hc

def Value (n : ℕ) (x : X) : Type :=
  match n with
  | 0 => Unit
  | 1 => ℝ
  | 2 => Additive Circle
  | 3 => Additive (GermQuotient univ x)
  | _+4 => Unit

instance valueGroup (x : X) : (n : ℕ) → AddCommGroup (Value n x)
  | 0 | 1 | 2 | 3 | _+4 => by unfold Value; dsimp; infer_instance

abbrev Raw (X : Type) [TopologicalSpace X] (n : ℕ) := (x : X) → Value n x

def real (u : Raw X 1) : X → ℝ := u

def unit (u : Raw X 2) : X → Circle := u

def line (u : Raw X 3) : Line X := u

def Admissible : (n : ℕ) → AddSubgroup (Raw X n)
  | 0 => ⊤
  | 1 => {
    carrier := {u | Continuous (real u)}
    zero_mem' := continuous_const
    add_mem' := fun h k => Continuous.add h k
    neg_mem' := fun h => Continuous.neg h
  }
  | 2 => ⊤
  | 3 => {
    carrier := {u | (line u).LocallyTrivial}
    zero_mem' := Line.locallyTrivial_one
    add_mem' := fun h k => Line.LocallyTrivialOn.mul h k
    neg_mem' := fun h => Line.LocallyTrivialOn.inv h
  }
  | _+4 => ⊤

def rawDiff : (n : ℕ) → Raw X n →+ Raw X (n+1)
  | 0 => 0
  | 1 => {
    toFun := fun u => show X → Circle from Circle.exp ∘ real u
    map_zero' := funext fun _ => Circle.exp_zero
    map_add' := fun _ _ => funext fun _ => Circle.exp_add _ _
  }
  | 2 => {
    toFun := fun u => Line.of (unit u)
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  | _+3 => 0

theorem rawDiff_mem (n : ℕ) (u : Raw X n) : rawDiff n u ∈ Admissible (n+1) := by
  match n with
  | 2 => exact Line.locallyTrivial_of _
  | 0 | _+3 => exact (Admissible _).zero_mem
  | 1 => trivial

theorem rawDiff_rawDiff (n : ℕ) (u : Raw X n) (h : u ∈ Admissible n) :
    rawDiff _ (rawDiff n u) = 0 := by
  match n with
  | 1 =>
    exact Line.has_iff_eq.mp <| Line.has_one.mpr <| Circle.exp.continuous.comp h
  | 0 => exact map_zero (rawDiff _)
  | _+2 => rfl

theorem rawDiff_zero (n : ℕ) (u : Raw X n) (x : X)
    (h : ∀ᶠ y in 𝓝 x, u y = 0) : rawDiff n u x = 0 := by
  match n with
  | 0 | _+3 => rfl
  | 1 =>
    change Circle.exp (real u x) = 1
    rw [show real u x = 0 from h.self_of_nhds, Circle.exp_zero]
  | 2 =>
    change germ univ x (unit u) = Line.view univ x (1 : Line X)
    exact Line.at_one.mpr (continuousAt_const.congr (EventuallyEq.symm h))

def rawPull (hf : Continuous f) : (n : ℕ) → Raw Y n →+ Raw X n
  | 3 => {
    toFun := fun u => (line u).pull f
    map_zero' := Line.pull_one hf
    map_add' := fun u v => Line.pull_mul hf (line u) (line v)
  }
  | 0 | 1 | 2 | _+4 => ⟨⟨fun u x => u (f x),rfl⟩,fun _ _ => rfl⟩

variable {n : ℕ}

theorem rawPull_zero (hf : Continuous f) (u : Raw Y n) (x : X)
    (h : u (f x) = 0) : rawPull hf n u x = 0 := by
  match n with
  | 3 => exact Line.pull_val_zero hf (line u) x h
  | 0 | 1 | 2 | _+4 => exact h

theorem rawPull_zero_iff (hf : IsOpenEmbedding f) (u : Raw Y n) (x : X) :
    rawPull hf.continuous n u x = 0 ↔ u (f x) = 0 := by
  match n with
  | 3 => exact Line.pull_zero_iff hf (line u) x
  | 0 | 1 | 2 | _+4 => rfl

theorem rawPull_mem (hf : Continuous f) (u : Raw Y n) (h : u ∈ Admissible n) :
    rawPull hf n u ∈ Admissible n := by
  match n with
  | 3 => exact Line.LocallyTrivial.pull (L := line u) h hf
  | 1 => change Continuous (real u ∘ f); exact Continuous.comp (show Continuous (real u) from h) hf
  | 0 | 2 | _+4 => trivial

theorem rawPull_id (u : Raw X n) : rawPull continuous_id n u = u := by
  match n with
  | 3 => exact Line.pull_id (line u)
  | 0 | 1 | 2 | _+4 => rfl

theorem rawPull_comp (hf : Continuous f) (hg : Continuous g) (u : Raw Z n) :
    rawPull (hg.comp hf) n u = rawPull hf n (rawPull hg n u) := by
  match n with
  | 3 => exact Line.pull_comp (line u) _ hf
  | 0 | 1 | 2 | _+4 => rfl

theorem rawPull_congr {f' : X → Y} {h : Continuous f} {h' : Continuous f'} (e : f = f') :
    rawPull h n = rawPull h' n := by cases e; rfl

theorem rawPull_rawDiff (hf : Continuous f) (u : Raw Y n) :
    rawPull hf _ (rawDiff n u) = rawDiff n (rawPull hf n u) := by
  match n with
  | 2 => exact Line.pull_of hf (unit u)
  | 0 | 1 | _+3 => rfl

theorem rawPull_surjective (hf : Continuous f) (hi : Injective f) (n : ℕ) :
    Surjective (rawPull hf n) := by
  intro u
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0,funext fun x => isEmptyElim x⟩
  | inr h =>
    have e := (leftInverse_invFun hi).id
    match n with
    | 3 =>
      exact ⟨(line u).pull (invFun f),
        show ((line u).pull _).pull f = line u by rw [← Line.pull_comp _ _ hf,e,Line.pull_id]⟩
    | 0 | 1 | 2 | _+4 =>
      exact ⟨fun y => u (invFun f y), funext (fun x =>
        congrArg (fun x => u x) (leftInverse_invFun hi x))⟩

theorem mem_of_rawPull (hf : IsOpenEmbedding f) (v : Raw Y n)
    (h : rawPull hf.continuous n v ∈ Admissible n)
    (z : ∀ y ∉ range f, ∀ᶠ t in 𝓝 y, v t = 0) :
    v ∈ Admissible n := by
  match n with
  | 0 | 2 | _+4 => trivial
  | 1 =>
    change Continuous (real v)
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ range f
    · obtain ⟨x, rfl⟩ := hy
      have h' : ContinuousAt (real v ∘ f) x :=
        Continuous.continuousAt (show Continuous (real v ∘ f) from h)
      unfold ContinuousAt
      rw [← hf.map_nhds_eq, tendsto_map'_iff]
      exact h'
    · exact continuousAt_const.congr (EventuallyEq.symm (z y hy))
  | 3 =>
    change (line v).LocallyTrivial
    apply Line.LocallyTrivialOn.loc
    intro y _
    rw [nhdsWithin_univ]
    by_cases hy : y ∈ range f
    · exact ⟨_, hf.isOpen_range.mem_nhds hy, Line.locallyTrivialOn_range hf.isEmbedding _ h⟩
    · let s := {t | v t = 0}
      exact ⟨s, z y hy, (Line.locallyTrivial_one.on s).matched
        (Line.eqOn_of_val (fun _ h => Eq.symm h))⟩

def compactlySupported (n : ℕ) : AddSubgroup (Raw X n) where
  carrier := {u | ∀ᶠ x in cocompact X, u x = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' h k := (Eventually.and h k).mono
    (fun _ e => (congrArg₂ (· + ·) e.1 e.2).trans (zero_add _))
  neg_mem' h := Eventually.mono h
    (fun _ e => (congrArg Neg.neg e).trans neg_zero)

def Cochain (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ↥(Admissible (X := X) n ⊓ compactlySupported n)
deriving AddCommGroup

def raw : Cochain X n →+ Raw X n :=
  (Admissible n ⊓ compactlySupported n).subtype

theorem raw_inj : Injective (raw (X := X) (n := n)) :=
  Subtype.val_injective

namespace Cochain

theorem admissible (u : Cochain X n) : raw u ∈ Admissible n :=
  u.property.1

theorem tail (u : Cochain X n) : ∀ᶠ x in cocompact X, raw u x = 0 :=
  u.property.2

def mk (v : Raw X n) (hg : v ∈ Admissible n)
    (ht : ∀ᶠ x in cocompact X, v x = 0) : Cochain X n :=
  ⟨v, hg, ht⟩

def support (u : Cochain X n) := closure {x | raw u x ≠ 0}

theorem support_closed (u : Cochain X n) : IsClosed u.support := isClosed_closure

theorem support_le {u : Cochain X n} {k : Set X} (hk : IsClosed k)
    (h : ∀ x ∉ k, raw u x = 0) : u.support ⊆ k :=
  closure_minimal (fun x hx => by by_contra h'; exact hx (h x h')) hk

theorem support_compact [T2Space X] (u : Cochain X n) : IsCompact u.support := by
  obtain ⟨k, hk, hs⟩ := mem_cocompact.mp u.tail
  exact hk.of_isClosed_subset u.support_closed (support_le hk.isClosed fun _ hx => hs hx)

theorem outside {u : Cochain X n} {x : X} (hx : x ∉ u.support) :
    raw u x = 0 := by
  by_contra h
  exact hx (subset_closure h)

theorem outside_iff {u : Cochain X n} {x : X} :
    x ∉ u.support ↔ ∀ᶠ t in 𝓝 x, raw u t = 0 := by
  rw [support, ← mem_compl_iff, ← interior_compl, mem_interior_iff_mem_nhds]
  rw [show {t | raw u t ≠ 0}ᶜ = {t | raw u t = 0} by ext; simp]
  rfl

end Cochain

theorem tail_of {k : Set X} (hk : IsCompact k) {p : X → Prop} (h : ∀ x ∉ k, p x) :
    ∀ᶠ x in cocompact X, p x :=
  mem_of_superset hk.compl_mem_cocompact fun x hx => h x hx

def d [T2Space X] (n : ℕ) : Cochain X n →+ Cochain X (n+1) where
  toFun u := Cochain.mk _ (rawDiff_mem n (raw u))
    (tail_of u.support_compact fun x hx => rawDiff_zero n _ x (Cochain.outside_iff.mp hx))
  map_zero' := raw_inj (map_zero (rawDiff _))
  map_add' u v := raw_inj (map_add (rawDiff _) (raw u) (raw v))

theorem raw_d [T2Space X] (u : Cochain X n) :
    raw (d n u) = rawDiff n (raw u) := rfl

variable [T2Space X] [T2Space Y] [T2Space Z]

theorem d_d (u : Cochain X n) : d _ (d n u) = 0 :=
  raw_inj (rawDiff_rawDiff _ _ u.admissible)

theorem support_d (u : Cochain X n) : (d n u).support ⊆ u.support :=
  Cochain.support_le u.support_closed fun x hx => rawDiff_zero n _ x (Cochain.outside_iff.mp hx)

section
omit [T2Space X]

def cochainPull (hf : IsProperMap f) (n : ℕ) : Cochain Y n →+ Cochain X n where
  toFun u := Cochain.mk _ (rawPull_mem hf.continuous _ u.admissible)
    (tail_of (hf.isCompact_preimage u.support_compact) fun x hx =>
      rawPull_zero _ _ x (Cochain.outside hx))
  map_zero' := raw_inj (map_zero (rawPull _ _))
  map_add' u v := raw_inj (map_add (rawPull _ _) (raw u) (raw v))

theorem raw_cochainPull (hf : IsProperMap f) (u : Cochain Y n) :
    raw (cochainPull hf n u) = rawPull hf.continuous n (raw u) := rfl

theorem cochainPull_comp (hf : IsProperMap f) (hg : IsProperMap g) (u : Cochain Z n) :
    cochainPull (hg.comp hf) n u = cochainPull hf n (cochainPull hg n u) :=
  raw_inj (rawPull_comp _ _ _)

end

theorem cochainPull_id (u : Cochain X n) : cochainPull isProperMap_id n u = u :=
  raw_inj (rawPull_id _)

theorem cochainPull_d (hf : IsProperMap f) (u : Cochain Y n) :
    cochainPull hf _ (d n u) = d n (cochainPull hf n u) :=
  raw_inj (rawPull_rawDiff _ _)

def Extends (hf : IsOpenEmbedding f) (u : Cochain X n) (v : Cochain Y n) : Prop :=
  rawPull hf.continuous n (raw v) = raw u ∧ ∀ y ∉ range f, raw v y = 0

section
omit [T2Space X] [T2Space Y]
variable {hf : IsOpenEmbedding f} {u u' : Cochain X n} {v v' : Cochain Y n}

theorem Extends.add (h : Extends hf u v) (h' : Extends hf u' v') :
    Extends hf (u+u') (v+v') := by
  constructor
  · rw [map_add, map_add, map_add, h.1, h'.1]
  · intro y hy
    rw [map_add, Pi.add_apply, h.2 y hy, h'.2 y hy, add_zero]

theorem Extends.uniq (h : Extends hf u v) (h' : Extends hf u v') :
    v = v' := by
  refine raw_inj (funext fun y => ?_)
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    rw [← sub_eq_zero, ← Pi.sub_apply, ← rawPull_zero_iff hf]
    rw [map_sub, h.1, h'.1, sub_self]
    rfl
  · rw [h.2 y hy, h'.2 y hy]

end

theorem exists_ext (hf : IsOpenEmbedding f) (u : Cochain X n) :
    ∃ v, Extends hf u v ∧ v.support ⊆ f '' u.support := by
  classical
  obtain ⟨w, hw⟩ := rawPull_surjective hf.continuous hf.injective n (raw u)
  let r : Raw Y n := fun y => if y ∈ range f then w y else 0
  have e : rawPull hf.continuous n r = raw u := by
    rw [← hw, ← sub_eq_zero, ← map_sub]
    exact funext fun x => rawPull_zero _ _ x (by simp [r])
  have K := u.support_compact.image hf.continuous
  have rz (y) (hy : y ∉ f '' u.support) : r y = 0 := by
    by_cases h : y ∈ range f
    · obtain ⟨x, rfl⟩ := h
      rw [← rawPull_zero_iff hf, e]
      exact Cochain.outside (fun hx => hy ⟨x, hx, rfl⟩)
    · exact ite_eq_right h
  have g : r ∈ Admissible n :=
    mem_of_rawPull hf _ (by rw [e]; exact u.admissible)
      (fun y hy => mem_of_superset
        (K.isClosed.isOpen_compl.mem_nhds (fun h => hy (image_subset_range _ _ h)))
        (fun t ht => rz t ht))
  exact ⟨Cochain.mk r g (tail_of K rz), ⟨e, fun _ h => ite_eq_right h⟩,
      Cochain.support_le K.isClosed rz⟩

def cochainPush (hf : IsOpenEmbedding f) (n : ℕ) : Cochain X n →+ Cochain Y n where
  toFun u := (exists_ext hf u).choose
  map_zero' := (exists_ext hf 0).choose_spec.1.uniq
    ⟨map_zero (rawPull _ _), fun _ _ => rfl⟩
  map_add' u v := (exists_ext hf _).choose_spec.1.uniq
    ((exists_ext hf u).choose_spec.1.add (exists_ext hf v).choose_spec.1)

theorem cochainPush_ext (hf : IsOpenEmbedding f) (u : Cochain X n) :
    Extends hf u (cochainPush hf n u) :=
  (exists_ext hf u).choose_spec.1

theorem cochainPush_support (hf : IsOpenEmbedding f) (u : Cochain X n) :
    (cochainPush hf n u).support ⊆ f '' u.support :=
  (exists_ext hf u).choose_spec.2

theorem cochainPush_inj (hf : IsOpenEmbedding f) : Injective (cochainPush hf n) := by
  intro u v h
  apply raw_inj
  rw [← (cochainPush_ext hf u).1, ← (cochainPush_ext hf v).1, h]

theorem cochainPush_d (hf : IsOpenEmbedding f) (u : Cochain X n) :
    cochainPush hf _ (d n u) = d n (cochainPush hf n u) := by
  apply (cochainPush_ext hf _).uniq
  constructor
  · rw [raw_d, raw_d, rawPull_rawDiff, (cochainPush_ext hf u).1]
  · intro y hy
    exact Cochain.outside fun h => hy (image_subset_range _ _ (cochainPush_support _ _
          (support_d _ h)))

theorem cochainPush_id (u : Cochain X n) : cochainPush IsOpenEmbedding.id n u = u :=
  (cochainPush_ext _ _).uniq ⟨rawPull_id _, fun x hx => (hx ⟨x, rfl⟩).elim⟩

theorem cochainPush_comp (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (u : Cochain X n) :
    cochainPush (hg.comp hf) n u = cochainPush hg n (cochainPush hf n u) := by
  apply (cochainPush_ext _ _).uniq
  constructor
  · rw [rawPull_comp hf.continuous hg.continuous, (cochainPush_ext hg _).1,
        (cochainPush_ext hf _).1]
  · intro z hz
    apply Cochain.outside
    intro h
    obtain ⟨y, hy, rfl⟩ := cochainPush_support _ _ h
    obtain ⟨x, _, rfl⟩ := cochainPush_support _ _ hy
    exact hz ⟨x, rfl⟩

theorem cochainPush_range (hf : IsOpenEmbedding f) (v : Cochain Y n) :
    v ∈ range (cochainPush hf n) ↔ v.support ⊆ range f := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (cochainPush_support _ _).trans (image_subset_range ..)
  · intro h
    have k : IsCompact (f ⁻¹' v.support) := by
      rw [hf.isEmbedding.isCompact_iff, image_preimage_eq_of_subset h]
      exact v.support_compact
    let u := Cochain.mk _ (rawPull_mem hf.continuous _ v.admissible)
      (tail_of k fun x hx => rawPull_zero _ _ x (Cochain.outside hx))
    exact ⟨u, (cochainPush_ext hf u).uniq ⟨rfl, fun y hy =>
      Cochain.outside (fun hv => hy (h hv))⟩⟩

theorem cochainBase_change
    {W : Type} [TopologicalSpace W] [T2Space W]
    {p : W → X} {i : W → Z} {j : X → Y} {q : Z → Y}
    (hp : IsProperMap p) (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hq : IsProperMap q)
    (he : j ∘ p = q ∘ i) (hc : q ⁻¹' range j ⊆ range i) (u : Cochain X n) :
    cochainPull hq n (cochainPush hj n u) = cochainPush hi n (cochainPull hp n u) := by
  symm
  apply (cochainPush_ext _ _).uniq
  constructor
  · rw [raw_cochainPull, ← rawPull_comp, ← rawPull_congr (h := hj.continuous.comp hp.continuous) he,
        rawPull_comp hp.continuous hj.continuous, (cochainPush_ext hj _).1]
    rfl
  · intro z hz
    exact rawPull_zero _ _ z ((cochainPush_ext hj u).2 (q z) (fun h => hz (hc h)))

omit [T2Space Z] in
theorem cochainPull_push_zero (hf : IsOpenEmbedding f)
    {p : Z → Y} (hp : IsProperMap p)
    (h : ∀ z, p z ∉ range f) (u : Cochain X n) :
    cochainPull hp n (cochainPush hf n u) = 0 :=
  raw_inj (funext fun z => rawPull_zero _ _ z ((cochainPush_ext hf u).2 (p z) (h z)))

section
omit [T2Space X]
namespace Cochain

def real (a : Cochain X 1) := Hc.real (raw a)

def unit (b : Cochain X 2) := Hc.unit (raw b)

def line (c : Cochain X 3) := Hc.line (raw c)

theorem real_inj : Injective (Cochain.real (X := X)) := fun _ _ h => raw_inj h

theorem unit_inj : Injective (Cochain.unit (X := X)) := fun _ _ h => raw_inj h

theorem line_inj : Injective (Cochain.line (X := X)) := fun _ _ h => raw_inj h

theorem continuous (a : Cochain X 1) : Continuous a.real := a.admissible

theorem real_compactlySupported (a : Cochain X 1) : a.real =ᶠ[cocompact X] 0 := a.tail

theorem unit_compactlySupported (b : Cochain X 2) : b.unit =ᶠ[cocompact X] 1 := b.tail

theorem line_compactlySupported (c : Cochain X 3) : c.line.CompactlySupported := c.tail

theorem locallyTrivial (c : Cochain X 3) : c.line.LocallyTrivial := c.admissible

end Cochain

def realCochain (a : X → ℝ) (ha : Continuous a) (h : a =ᶠ[cocompact X] 0) :
    Cochain X 1 := Cochain.mk a ha h

def unitCochain (b : X → Circle) (h : b =ᶠ[cocompact X] 1) :
    Cochain X 2 := Cochain.mk b trivial h

def lineCochain (L : Line X) (hL : L.LocallyTrivial) (h : L.CompactlySupported) :
    Cochain X 3 := Cochain.mk L hL h

end

theorem d_real_eq (a : Cochain X 1) (b : Cochain X 2) :
    d 1 a = b ↔ Circle.exp ∘ a.real = b.unit :=
  Cochain.unit_inj.eq_iff.symm

theorem d_unit_eq (b : Cochain X 2) (c : Cochain X 3) :
    d 2 b = c ↔ c.line.IsSection b.unit := by
  rw [Line.has_iff_eq]
  exact Cochain.line_inj.eq_iff.symm

theorem d_unit_zero (b : Cochain X 2) :
    d 2 b = 0 ↔ Continuous b.unit := (d_unit_eq _ _).trans Line.has_one

theorem d_line_zero (c : Cochain X 3) : d 3 c = 0 := raw_inj rfl

theorem d_zero (a : Cochain X 0) : d 0 a = 0 := raw_inj rfl

omit [T2Space X] in
theorem cochain_subsingleton_of_high (a : Cochain X (n+4)) : a = 0 :=
  raw_inj (funext fun _ => rfl)

end Hc

end

end OAI.Topology.HermitianLine

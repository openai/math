import Mathlib.Analysis.Complex.Circle

/-!
Hermitian lines are described by germs of circle-valued frames. Their operations include tensor
products, inverses and pullbacks.
-/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def continuousGerms (s : Set X) (x : X) : Subgroup (X → Circle) where
  carrier := {f | ContinuousWithinAt f s x}
  one_mem' := continuousWithinAt_const
  mul_mem' hf hg := ContinuousWithinAt.mul hf hg
  inv_mem' hf := ContinuousWithinAt.inv hf

abbrev GermQuotient (s : Set X) (x : X) := (X → Circle) ⧸ continuousGerms s x

abbrev germ (s : Set X) (x : X) : (X → Circle) →* GermQuotient s x := QuotientGroup.mk' _

theorem germ_eq {s : Set X} {x : X} {f g : X → Circle} :
    germ s x f = germ s x g ↔ ContinuousWithinAt (f / g) s x :=
  QuotientGroup.eq_iff_div_mem

def restrictGerm (s : Set X) (x : X) : GermQuotient univ x →* GermQuotient s x :=
  QuotientGroup.map _ _ (.id _) fun _ h =>
    ContinuousWithinAt.mono h (subset_univ s)

/-- A raw line. No local triviality assumed. -/
def Line (X : Type*) [TopologicalSpace X] := (x : X) → GermQuotient univ x
deriving CommGroup

namespace Line

def val (L : Line X) : (x : X) → GermQuotient univ x := L

def view (s : Set X) (x : X) : Line X →* GermQuotient s x :=
  (restrictGerm s x).comp ⟨⟨(fun L => val L x), rfl⟩, fun _ _ => rfl⟩

def of : (X → Circle) →* Line X :=
  ⟨⟨(fun f x => germ univ x f), rfl⟩, fun _ _ => rfl⟩

def SectionWithinAt (L : Line X) (f : X → Circle) (s : Set X) (x : X) : Prop :=
  germ s x f = view s x L

abbrev SectionAt (L : Line X) (f : X → Circle) (x : X) := L.SectionWithinAt f univ x

def SectionOn (L : Line X) (f : X → Circle) (s : Set X) : Prop :=
  ∀ x ∈ s, L.SectionWithinAt f s x

def IsSection (L : Line X) (f : X → Circle) : Prop :=
  ∀ x, L.SectionAt f x

def EqOn (L M : Line X) (s : Set X) : Prop :=
  ∀ x ∈ s, view s x L = view s x M

def repr (L : Line X) (x : X) : X → Circle := Quotient.out (val L x)

theorem germ_repr (L : Line X) (x : X) :
    germ univ x (L.repr x) = L.val x := QuotientGroup.out_eq' _

theorem within_repr (L : Line X) (s : Set X) (x : X) : L.SectionWithinAt (L.repr x) s x :=
  congrArg (restrictGerm s x) (germ_repr L x)

theorem at_repr (L : Line X) (x : X) : L.SectionAt (L.repr x) x := L.within_repr ..

theorem view_univ (L : Line X) (x : X) : view univ x L = L.val x :=
  (L.within_repr univ x).symm.trans (germ_repr L x)

variable {L M N : Line X} {f g : X → Circle} {s t : Set X} {x : X}

theorem within_of : (of g).SectionWithinAt f s x ↔ ContinuousWithinAt (f / g) s x := germ_eq

theorem has_of (f : X → Circle) : (of f).IsSection f := fun _ => rfl

theorem within_one : (1 : Line X).SectionWithinAt f s x ↔ ContinuousWithinAt f s x := by
  simpa only [map_one, div_one] using (within_of (g := 1) (f := f) (s := s) (x := x))

theorem at_one : (1 : Line X).SectionAt f x ↔ ContinuousAt f x :=
  within_one.trans (continuousWithinAt_univ ..)

theorem SectionWithinAt.sectionWithinAt_iff_ratio (h : L.SectionWithinAt g s x) :
    L.SectionWithinAt f s x ↔ ContinuousWithinAt (f / g) s x :=
  ⟨fun h' => germ_eq.mp (h'.trans h.symm), fun h' => (germ_eq.mpr h').trans h⟩

theorem within_iff :
    L.SectionWithinAt f s x ↔ ContinuousWithinAt (f / L.repr x) s x :=
  (L.within_repr s x).sectionWithinAt_iff_ratio

theorem SectionWithinAt.continuous (h : L.SectionWithinAt f s x) (h' : L.SectionWithinAt g s x) :
    ContinuousWithinAt (f / g) s x := h'.sectionWithinAt_iff_ratio.mp h

theorem SectionAt.continuousAt (h : L.SectionAt f x) (h' : L.SectionAt g x) :
    ContinuousAt (f / g) x := (continuousWithinAt_univ ..).mp (h.continuous h')

theorem SectionWithinAt.mul (h : L.SectionWithinAt f s x) (h' : M.SectionWithinAt g s x) :
    (L * M).SectionWithinAt (f * g) s x := by
  unfold SectionWithinAt
  rw [map_mul, map_mul, h, h']

theorem SectionWithinAt.div (h : L.SectionWithinAt f s x) (h' : M.SectionWithinAt g s x) :
    (L / M).SectionWithinAt (f / g) s x := by
  unfold SectionWithinAt
  rw [map_div, map_div, h, h']

theorem SectionWithinAt.inv (h : L.SectionWithinAt f s x) : L⁻¹.SectionWithinAt f⁻¹ s x := by
  unfold SectionWithinAt
  rw [map_inv, map_inv, h]

theorem SectionWithinAt.mono (h : L.SectionWithinAt f s x) (hs : t ⊆ s) : L.SectionWithinAt f t x :=
  within_iff.mpr ((within_iff.mp h).mono hs)

theorem SectionAt.within (h : L.SectionAt f x) (s : Set X) : L.SectionWithinAt f s x :=
  h.mono (subset_univ _)

theorem SectionWithinAt.enlarge (h : L.SectionWithinAt f s x) (hs : s ∈ 𝓝[t] x) :
    L.SectionWithinAt f t x :=
  within_iff.mpr ((within_iff.mp h).mono_of_mem_nhdsWithin hs)

theorem SectionWithinAt.at_of_mem (h : L.SectionWithinAt f s x) (hs : s ∈ 𝓝 x) : L.SectionAt f x :=
  h.enlarge (by rwa [nhdsWithin_univ])

theorem SectionWithinAt.congr (h : L.SectionWithinAt f s x)
    (he : g =ᶠ[𝓝[s] x] f) (hx : g x = f x) :
    L.SectionWithinAt g s x :=
  within_iff.mpr ((within_iff.mp h).congr_of_eventuallyEq
    (he.div (EventuallyEq.refl ..)) (congrArg (· / L.repr x x) hx))

theorem SectionWithinAt.congr' (h : L.SectionWithinAt f s x) (hx : x ∈ s)
    (he : g =ᶠ[𝓝[s] x] f) : L.SectionWithinAt g s x :=
  h.congr he (he.eq_of_nhdsWithin hx)

theorem SectionAt.congrAt (h : L.SectionAt f x) (he : g =ᶠ[𝓝 x] f) : L.SectionAt g x :=
  h.congr' (mem_univ x) (by rwa [nhdsWithin_univ])

theorem SectionWithinAt.union (h : L.SectionWithinAt f s x) (h' : L.SectionWithinAt f t x) :
    L.SectionWithinAt f (s ∪ t) x :=
  within_iff.mpr ((within_iff.mp h).union (within_iff.mp h'))

theorem SectionOn.mul (hf : L.SectionOn f s) (hg : M.SectionOn g s) :
    (L * M).SectionOn (f * g) s :=
  fun x hx => (hf x hx).mul (hg x hx)

theorem SectionOn.inv (hf : L.SectionOn f s) : L⁻¹.SectionOn f⁻¹ s := fun x hx => (hf x hx).inv

theorem SectionOn.continuous (hf : L.SectionOn f s) (hg : L.SectionOn g s) :
    ContinuousOn (f / g) s :=
  fun x hx => (hf x hx).continuous (hg x hx)

theorem on_one : (1 : Line X).SectionOn f s ↔ ContinuousOn f s := by
  simp only [SectionOn, within_one, ContinuousOn]

theorem IsSection.mul (hf : L.IsSection f) (hg : M.IsSection g) :
    (L * M).IsSection (f * g) :=
  fun x => (hf x).mul (hg x)

theorem IsSection.div (hf : L.IsSection f) (hg : M.IsSection g) :
    (L / M).IsSection (f / g) :=
  fun x => (hf x).div (hg x)

theorem IsSection.continuous (hf : L.IsSection f) (hg : L.IsSection g) :
    Continuous (f / g) := continuous_iff_continuousAt.mpr <|
  fun x => (hf x).continuousAt (hg x)

theorem has_one : (1 : Line X).IsSection f ↔ Continuous f := by
  simp only [IsSection, at_one, continuous_iff_continuousAt]

theorem SectionOn.mono (h : L.SectionOn f s) (hs : t ⊆ s) : L.SectionOn f t :=
  fun x hx => (h x (hs hx)).mono hs

theorem IsSection.on (h : L.IsSection f) (s : Set X) : L.SectionOn f s :=
  fun x _ => (h x).within s

theorem on_univ : L.SectionOn f univ ↔ L.IsSection f :=
  ⟨fun h x => h x trivial, fun h => h.on _⟩

theorem SectionOn.congr (h : L.SectionOn f s) (he : Set.EqOn g f s) :
    L.SectionOn g s :=
  fun x hx => (h x hx).congr' hx (mem_of_superset self_mem_nhdsWithin he)

theorem SectionOn.at_of_mem (h : L.SectionOn f s) (hs : s ∈ 𝓝 x) : L.SectionAt f x :=
  (h x (mem_of_mem_nhds hs)).at_of_mem hs

theorem SectionOn.loc (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, L.SectionOn f t) : L.SectionOn f s := by
  intro x hx
  obtain ⟨t, ht, h⟩ := h x hx
  exact (h x (mem_of_mem_nhdsWithin hx ht)).enlarge ht

theorem SectionOn.union (h : L.SectionOn f s) (h' : L.SectionOn f t)
    (hs : IsClosed s) (ht : IsClosed t) : L.SectionOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · exact (h x hxs).union (h' x hxt)
    refine (h x hxs).enlarge ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (ht.isOpen_compl.mem_nhds hxt)) (by grind)
  · refine (h' x (hx.resolve_left hxs)).enlarge ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (hs.isOpen_compl.mem_nhds hxs)) (by grind)

theorem eqOn_iff : L.EqOn M s ↔ (L / M).SectionOn 1 s := by
  simp only [EqOn, SectionOn, SectionWithinAt, map_one, map_div]
  exact ⟨fun h x hx => (div_eq_one.mpr (h x hx)).symm,
    fun h x hx => div_eq_one.mp (h x hx).symm⟩

theorem EqOn.mono (h : L.EqOn M s) (hs : t ⊆ s) : L.EqOn M t :=
  eqOn_iff.mpr ((eqOn_iff.mp h).mono hs)

theorem EqOn.symm (h : L.EqOn M s) : M.EqOn L s :=
  fun x hx => (h x hx).symm

theorem EqOn.trans (h : L.EqOn M s) (h' : M.EqOn N s) : L.EqOn N s :=
  fun x hx => (h x hx).trans (h' x hx)

theorem EqOn.refl (L : Line X) (s) : L.EqOn L s := fun _ _ => rfl

theorem EqOn.union (h : L.EqOn M s) (h' : L.EqOn M t)
    (hs : IsClosed s) (ht : IsClosed t) : L.EqOn M (s ∪ t) :=
  eqOn_iff.mpr ((eqOn_iff.mp h).union (eqOn_iff.mp h') hs ht)

theorem eqOn_univ : L.EqOn M univ ↔ L = M := by
  constructor
  · intro h
    refine funext fun x => ?_
    change L.val x = M.val x
    rw [← view_univ, ← view_univ]
    exact h x trivial
  · rintro rfl
    exact EqOn.refl _ _

theorem EqOn.mul {L' M' : Line X} (h : L.EqOn M s) (h' : L'.EqOn M' s) :
    (L * L').EqOn (M * M') s := by
  intro x hx; rw [map_mul, map_mul, h x hx, h' x hx]

theorem EqOn.div {L' M' : Line X} (h : L.EqOn M s) (h' : L'.EqOn M' s) :
    (L / L').EqOn (M / M') s := by
  intro x hx; rw [map_div, map_div, h x hx, h' x hx]

theorem SectionWithinAt.matched (h : L.SectionWithinAt f s x) (e : L.EqOn M s) (hx : x ∈ s) :
    M.SectionWithinAt f s x := h.trans (e x hx)

theorem SectionOn.matched (h : L.SectionOn f s) (e : L.EqOn M s) : M.SectionOn f s :=
  fun x hx => (h x hx).matched e hx

theorem on_iff_eqOn : L.SectionOn f s ↔ (of f).EqOn L s := Iff.rfl

theorem has_iff_eq : L.IsSection f ↔ of f = L := by
  rw [← on_univ, on_iff_eqOn, eqOn_univ]

def pull (L : Line X) (p : Y → X) : Line Y :=
  fun y => germ univ y (L.repr (p y) ∘ p)

variable {p p' : Y → X} {y : Y} {r : Set Y}

theorem pull_within (L : Line X) (p : Y → X) (r y) :
    (L.pull p).SectionWithinAt (L.repr (p y) ∘ p) r y := rfl

theorem SectionWithinAt.pull' (h : L.SectionWithinAt f s (p y))
    (hp : Tendsto p (𝓝[r] y) (𝓝[s] (p y))) :
    (L.pull p).SectionWithinAt (f ∘ p) r y :=
  (L.pull_within p r y).sectionWithinAt_iff_ratio.mpr (show ContinuousWithinAt ((f / L.repr (p y)) ∘
        p) r y from
    Tendsto.comp (within_iff.mp h) hp)

theorem SectionWithinAt.pull (h : L.SectionWithinAt f s (p y)) (hp : ContinuousWithinAt p r y)
    (hm : MapsTo p r s) :
    (L.pull p).SectionWithinAt (f ∘ p) r y :=
  h.pull' (hp.tendsto_nhdsWithin hm)

theorem SectionAt.pullAt (h : L.SectionAt f (p y)) (hp : ContinuousAt p y) :
    (L.pull p).SectionAt (f ∘ p) y :=
  h.pull hp.continuousWithinAt (mapsTo_univ ..)

theorem SectionOn.pull (h : L.SectionOn f s) (hp : ContinuousOn p r) (hm : MapsTo p r s) :
    (L.pull p).SectionOn (f ∘ p) r :=
  fun y hy => (h (p y) (hm hy)).pull (hp y hy) hm

theorem IsSection.pull (h : L.IsSection f) (hp : Continuous p) : (L.pull p).IsSection (f ∘ p) :=
  fun y => (h (p y)).pullAt hp.continuousAt

theorem pull_congr (L : Line X) (he : Set.EqOn p p' r) :
    (L.pull p).EqOn (L.pull p') r := by
  intro y hy
  refine (L.pull_within p r y).symm.trans ?_
  apply (L.pull_within p' r y).congr' hy
  rw [he hy]
  exact mem_of_superset self_mem_nhdsWithin (fun z hz => congrArg _ (he hz))

theorem EqOn.pull (e : L.EqOn M s) (hp : ContinuousOn p r) (hm : MapsTo p r s) :
    (L.pull p).EqOn (M.pull p) r :=
  fun y hy => (L.pull_within p r y).symm.trans
    (((L.within_repr s _).matched e (hm hy)).pull (hp y hy) hm)

theorem pull_id (L : Line X) : L.pull id = L :=
  eqOn_univ.mp fun x _ =>
    (L.pull_within id univ x).symm.trans (L.at_repr x)

/-- Only the inner map needs to be continuous. -/
theorem pull_comp_on (L : Line X) (p : Y → X) {q : Z → Y} {w : Set Z}
    (hq : ContinuousOn q w) :
    (L.pull (p ∘ q)).EqOn ((L.pull p).pull q) w :=
  fun z hz => (L.pull_within (p ∘ q) w z).symm.trans
    ((L.pull_within p univ _).pull (hq z hz) (mapsTo_univ ..))

theorem pull_comp (L : Line X) (p : Y → X) {q : Z → Y} (hq : Continuous q) :
    L.pull (p ∘ q) = (L.pull p).pull q :=
  eqOn_univ.mp (L.pull_comp_on p hq.continuousOn)

theorem pull_of_on (hp : ContinuousOn p r) (f : X → Circle) :
    ((of f).pull p).EqOn (of (f ∘ p)) r :=
  fun y hy => ((has_of f (p y)).pull (hp y hy) (mapsTo_univ ..)).symm

theorem pull_inv_on (hp : ContinuousOn p r) (L : Line X) :
    (L⁻¹.pull p).EqOn (L.pull p)⁻¹ r :=
  fun y hy =>
    ((L.at_repr (p y)).inv.pull (hp y hy) (mapsTo_univ ..)).symm.trans
      (L.pull_within p r y).inv

theorem pull_of (hp : Continuous p) (f : X → Circle) :
    (of f).pull p = of (f ∘ p) :=
  eqOn_univ.mp (pull_of_on hp.continuousOn f)

theorem pull_one (hp : Continuous p) : (1 : Line X).pull p = 1 :=
  pull_of hp 1

theorem pull_inv (hp : Continuous p) (L : Line X) :
    L⁻¹.pull p = (L.pull p)⁻¹ :=
  eqOn_univ.mp (pull_inv_on hp.continuousOn L)

theorem pull_mul_on (hp : ContinuousOn p r) (L M : Line X) :
    ((L * M).pull p).EqOn (L.pull p * M.pull p) r :=
  fun y hy =>
    (((L.at_repr (p y)).mul (M.at_repr _)).pull (hp y hy) (mapsTo_univ ..)).symm.trans
      ((L.pull_within p r y).mul (M.pull_within p r y))

theorem pull_div_on (hp : ContinuousOn p r) (L M : Line X) :
    ((L / M).pull p).EqOn (L.pull p / M.pull p) r :=
  fun y hy =>
    (((L.at_repr (p y)).div (M.at_repr _)).pull (hp y hy) (mapsTo_univ ..)).symm.trans
      ((L.pull_within p r y).div (M.pull_within p r y))

theorem pull_mul (hp : Continuous p) (L M : Line X) :
    (L * M).pull p = L.pull p * M.pull p :=
  eqOn_univ.mp (pull_mul_on hp.continuousOn L M)

theorem pull_div (hp : Continuous p) (L M : Line X) :
    (L / M).pull p = L.pull p / M.pull p :=
  eqOn_univ.mp (pull_div_on hp.continuousOn L M)

def model (d : X → X → Circle) : Line X :=
  fun x => germ univ x (d x)

theorem view_model (s) (x : X) (d : X → X → Circle) :
    view s x (model d) = germ s x (d x) := rfl

/-- Local triviality on restriction. -/
def LocallyTrivialOn (L : Line X) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ f t, t ∈ 𝓝[s] x ∧ L.SectionOn f t

abbrev LocallyTrivial (L : Line X) : Prop := L.LocallyTrivialOn univ

theorem SectionOn.locallyTrivialOn (h : L.SectionOn f s) : L.LocallyTrivialOn s :=
  fun _ _ => ⟨f, s, self_mem_nhdsWithin, h⟩

theorem IsSection.locallyTrivial (h : L.IsSection f) : L.LocallyTrivial :=
  (h.on _).locallyTrivialOn

theorem locallyTrivial_of (f : X → Circle) : (of f).LocallyTrivial :=
  (has_of f).locallyTrivial

theorem locallyTrivial_one : (1 : Line X).LocallyTrivial :=
  locallyTrivial_of 1

theorem LocallyTrivialOn.loc
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, L.LocallyTrivialOn t) : L.LocallyTrivialOn s := by
  intro x hx
  obtain ⟨t, ht, hb⟩ := h x hx
  obtain ⟨f, u, hu, hf⟩ := hb x (mem_of_mem_nhdsWithin hx ht)
  exact ⟨f, u, nhdsWithin_le_of_mem ht hu, hf⟩

theorem LocallyTrivialOn.mono (h : L.LocallyTrivialOn t) (hs : s ⊆ t) : L.LocallyTrivialOn s :=
  LocallyTrivialOn.loc fun _ _ => ⟨t, mem_of_superset self_mem_nhdsWithin hs, h⟩

theorem LocallyTrivial.on (h : L.LocallyTrivial) (s) : L.LocallyTrivialOn s :=
  h.mono (subset_univ _)

theorem LocallyTrivialOn.matched (h : L.LocallyTrivialOn s) (e : L.EqOn M s) :
    M.LocallyTrivialOn s := by
  intro x hx
  obtain ⟨f, t, ht, hf⟩ := h x hx
  exact ⟨f, s ∩ t, inter_mem self_mem_nhdsWithin ht,
    (hf.mono inter_subset_right).matched (e.mono inter_subset_left)⟩

theorem LocallyTrivialOn.mul (h : L.LocallyTrivialOn s) (h' : M.LocallyTrivialOn s) :
    (L * M).LocallyTrivialOn s := by
  intro x hx
  obtain ⟨f, t, ht, hf⟩ := h x hx
  obtain ⟨g, u, hu, hg⟩ := h' x hx
  exact ⟨f*g, t ∩ u, inter_mem ht hu,
    (hf.mono inter_subset_left).mul (hg.mono inter_subset_right)⟩

theorem LocallyTrivialOn.inv (h : L.LocallyTrivialOn s) : L⁻¹.LocallyTrivialOn s := by
  intro x hx
  obtain ⟨f, t, ht, hf⟩ := h x hx
  exact ⟨f⁻¹, t, ht, hf.inv⟩

theorem LocallyTrivialOn.div (h : L.LocallyTrivialOn s) (h' : M.LocallyTrivialOn s) :
    (L / M).LocallyTrivialOn s :=
  div_eq_mul_inv L M ▸ h.mul h'.inv

theorem LocallyTrivialOn.pull (h : L.LocallyTrivialOn s) (hp : ContinuousOn p r)
    (hm : MapsTo p r s) :
    (L.pull p).LocallyTrivialOn r := by
  intro y hy
  obtain ⟨f, t, ht, hf⟩ := h (p y) (hm hy)
  exact ⟨f ∘ p, r ∩ p ⁻¹' t, inter_mem self_mem_nhdsWithin
    ((hp y hy).tendsto_nhdsWithin hm ht),
    hf.pull (hp.mono inter_subset_left) (fun _ h => h.2)⟩

theorem LocallyTrivial.pull (h : L.LocallyTrivial) (hp : Continuous p) :
    (L.pull p).LocallyTrivial :=
  LocallyTrivialOn.pull h hp.continuousOn (mapsTo_univ ..)

end Line

end

end OAI.Topology.HermitianLine

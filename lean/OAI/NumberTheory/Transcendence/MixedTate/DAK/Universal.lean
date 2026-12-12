module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.GLPower
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Classify
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Skeletal

/-!
# Approximation of classifying spaces in probes

Using GL representability, EG up to a given chain degree is represented
by a cell B over BMat, such that its image in SmFT represents BG
up to that degree.

For large enough degree a finite family of classifying maps lifts
through B, and so does a relation on their images in the motive of BG.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial Filter

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK.Universal
open Modular.Segre BMat EBar Parts Classifier Cell

variable (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι]

abbrev obj (n : ℕ) : BMat k ι := ⟨GLPower.obj k ι n⟩

abbrev index (r n : ℕ) := PLift (n ≤ r)

lemma finite (r : ℕ) : Finite (Σ n, index r n) :=
  Finite.of_injective (β := Fin (r+1)) (fun s => ⟨s.1, Nat.lt_succ_of_le s.2.down⟩)
    (by
      rintro ⟨n,⟨_⟩⟩ ⟨m,⟨_⟩⟩ e
      obtain rfl : n = m := congrArg Fin.val e
      rfl)

@[implicit_reducible] def piece (r : ℕ) : Piece (total k ι) where
  I := index r
  finite := @Fintype.ofFinite _ (finite r)
  T s := obj k ι s.1
  simplex _ := lift (Words.write (GLPower.point k ι _))

abbrev under (r : ℕ) := (piece k ι r).along _ (project k ι)

variable {k ι} {r n : ℕ}

lemma under_word {S : SmFT k} (a : (under k ι r).Orbits S n) :
    Words.letters ((under k ι r).image a) =
      fun p => GLMap a.2 (GLPower.point k ι n p) := by
  change GLMap a.2 ∘ Words.letters
    (baseword (lift (Words.write (GLPower.point k ι n)))) = _
  rw [baseword_lift, Words.letters_write]
  rfl

lemma under_independent : (under k ι r).Independent := by
  rintro S n ⟨⟨_⟩,f⟩ ⟨⟨_⟩,g⟩ h
  have w := congrArg Words.letters h
  rw [under_word, under_word] at w
  obtain rfl : f = g := (GLPower.represents S).injective w
  rfl

lemma under_surjective {S : SmFT k} (h : n ≤ r) :
    Function.Surjective ((under k ι r).image (S := S) (n := n)) := by
  intro s
  obtain ⟨f,e⟩ := (GLPower.represents S).surjective (Words.letters s)
  exact ⟨⟨⟨h⟩,f⟩, Words.letters_injective ((under_word _).trans e)⟩

lemma word {S : BMat k ι} (a : (piece k ι r).Orbits S n) :
    baseword ((piece k ι r).image a) =
      (under k ι r).image (S := S.base) ⟨a.1,a.2.base⟩ :=
  baseword_twist (GLMap a.2.base) a.2.mat
    (lift (Words.write (GLPower.point k ι n)))

lemma vert {S : BMat k ι} (a : (piece k ι r).Orbits S n) :
    vertex ((piece k ι r).image a) 0 = a.2.mat := by
  change GLMap a.2.base (vertex (lift (Words.write (GLPower.point k ι n))) 0) * a.2.mat = _
  rw [vertex_lift, map_one, one_mul]

lemma surjective {S : BMat k ι} (h : n ≤ r) :
    Function.Surjective ((piece k ι r).image (S := S) (n := n)) := by
  intro s
  obtain ⟨a,e⟩ := under_surjective (S := S.base) (ι := ι) h (baseword s)
  exact ⟨⟨a.1, a.2, vertex s 0⟩, EBar.ext' ((word _).trans e) (vert _)⟩

lemma good : (piece k ι r).Good := by
  constructor
  · rintro S n ⟨⟨_⟩,f⟩ ⟨⟨_⟩,g⟩ h
    have w := congrArg baseword h
    have v := congrArg (vertex · 0) h
    rw [word, word] at w
    rw [vert, vert] at v
    have u := under_independent S.base n w
    obtain rfl : f = g := BMat.Hom.ext (eq_of_heq (Sigma.mk.inj u).2) v
    rfl
  · exact fun n i _ => surjective ((Nat.le_succ n).trans i.down) _

section
variable (k ι)

abbrev stage (r : ℕ) := (piece k ι r).cell good

abbrev classifier (r : ℕ) : Classifier (stage k ι r) :=
  (piece k ι r).realize good

abbrev classify (r : ℕ) := down (classifier k ι r)

end

lemma lifts {L : Cell (BMat k ι)} (f : Classifier L) (h : ∀ i, L.deg i ≤ r) :
    ∃ a, Classifier.pre a (classifier k ι r) = f :=
  YTools.liftThrough _
    (fun i => (piece k ι r).realize_surjective _ _ (fun _ _ => surjective (by have := h i; omega)))
    (fun _ => (piece k ι r).realize_injective _ _ _) _

lemma lifts_eventually {L : Cell (BMat k ι)} (f : Classifier L) :
    ∀ᶠ r in atTop, ∃ a, Classifier.pre a (classifier k ι r) = f := by
  have h : ∀ᶠ r : ℕ in atTop, ∀ i, L.deg i ≤ r :=
    eventually_all.mpr fun i => (eventually_ge_atTop (L.deg i).toNat).mono (fun _ _ => by omega)
  exact h.mono fun _ => lifts f

lemma exists_step (h : n ≤ r) :
    ∃ a, Classifier.pre a (classifier k ι r) = classifier k ι n :=
  lifts _ fun i => Int.ofNat_le.mpr (i.2.down.trans h)

def step (h : n ≤ r) : stage k ι n ⟶ stage k ι r :=
  (exists_step h).choose

lemma step_pre (h : n ≤ r) :
    Classifier.pre (step h) (classifier k ι r) = classifier k ι n :=
  (exists_step h).choose_spec

abbrev forward (h : n ≤ r) :=
  yonedaMap (forgetMap (step (k := k) (ι := ι) h))

lemma forward_classify (h : n ≤ r) : forward h ≫ classify k ι r = classify k ι n :=
  (down_pre _ _).symm.trans (congrArg down (step_pre h))

lemma classify_injective (s : (SmFT k)ᵒᵖ) (m) :
    Function.Injective (((classify k ι r).app s).f m) :=
  (piece k ι r).realizeAlong_injective _ _ _ under_independent s m

lemma classify_surjective (s : (SmFT k)ᵒᵖ) (m : ℤ) (h : -m ≤ r) :
    Function.Surjective (((classify k ι r).app s).f m) :=
  (piece k ι r).realizeAlong_surjective _ _ _ s (fun _ _ => under_surjective (by omega))

variable (F : Probe (SmFT k)ᵒᵖ)

variable (ι) in
lemma colim (i : ℤ) :
    IsDirectLimit.Add (fun _ _ h => F.map (forward h) i)
      (fun r => F.map (classify k ι r) i) := by
  refine F.direct _ _ ?_ i
  intro s m
  have comm {a b} (h : a ≤ b) x :
      ((classify k ι b).app s).f m (((forward h).app s).f m x) =
      ((classify k ι a).app s).f m x :=
    congrArg (fun f => (f.app s).f m x) (forward_classify h)
  constructor
  · intro a x
    exact classify_injective s m (comm _ _)
  · intro a b c h g x
    apply classify_injective s m
    rw [comm, comm, comm]
  · exact comm
  · exact fun y => ⟨(-m).toNat, classify_surjective s m (by omega) y⟩
  · exact fun h => ⟨_,le_rfl,congrArg _ (classify_injective s m h)⟩

lemma step_after {L : Cell (BMat k ι)} (a : L ⟶ stage k ι n) (h : n ≤ r) :
    Classifier.pre (a ≫ step h) (classifier k ι r) = Classifier.pre a (classifier k ι n) := by
  rw [Classifier.pre, yonedaMap_comp, Category.assoc]
  exact congrArg (Classifier.pre a) (step_pre h)

abbrev push {L L' : Cell (BMat k ι)} (a : L ⟶ L') (i) :=
  F.map (yonedaMap (forgetMap a)) i

lemma push_step {L : Cell (BMat k ι)} (a : L ⟶ stage k ι n)
    (h : n ≤ r) (i) (x) :
    F.map (forward h) i (push F a i x) = push F (a ≫ step h) i x := by
  unfold forward push forgetMap
  rw [mapMap_comp, yonedaMap_comp, Probe.map_comp_apply]

lemma finite_relation {I : Type*} [Fintype I]
    {S : Cell (BMat k ι)} {L : I → Cell (BMat k ι)}
    (f : Classifier S) (g : ∀ j, Classifier (L j))
    {i : ℤ} (x : F.H (ground S).yoneda i) (y : ∀ j, F.H (ground (L j)).yoneda i)
    (e : F.map (down f) i x = ∑ j, F.map (down (g j)) i (y j)) :
    ∃ (D : Cell (BMat k ι)) (g₀ : Classifier D)
      (a : S ⟶ D) (b : ∀ j, L j ⟶ D),
      (∀ j, 0 ≤ D.deg j) ∧ Classifier.pre a g₀ = f ∧ (∀ j, Classifier.pre (b j) g₀ = g j) ∧
      push F a i x = ∑ j, push F (b j) i (y j) := by
  have family : ∀ᶠ r in atTop, ∀ j, ∃ b, Classifier.pre b (classifier k ι r) = g j :=
    eventually_all.mpr fun j => lifts_eventually (g j)
  obtain ⟨r, ⟨a,rfl⟩, family⟩ := ((lifts_eventually f).and family).exists
  choose b hb using family
  have w : F.map (classify k ι r) i (push F a i x) =
      F.map (classify k ι r) i (∑ j, push F (b j) i (y j)) := by
    rw [map_sum]
    simpa only [← hb, down_pre, Probe.map_comp_apply] using e
  obtain ⟨s,h,u⟩ := (colim ι F i).eq w
  refine ⟨stage k ι s, classifier k ι s, a ≫ step h, fun j => b j ≫ step h,
    fun _ => Int.natCast_nonneg _, step_after a h, fun j => (step_after ..).trans (hb j), ?_⟩
  simpa only [map_sum, push_step] using u

end OAI.NumberTheory.Transcendence.MixedTate.DAK.Universal

module

public import OAI.Yamabe.TorusCap.EulerComparisonSplit
public import OAI.Yamabe.Gauge.PairIndex
public import OAI.Yamabe.Gauge.PairQuasiIsomorphism
import OAI.Yamabe.Fredholm.DeterminantTransport
import OAI.Yamabe.Fredholm.ColumnStabilization
import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Gauge.DeterminantMap
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Change of gauge fixing at the linear level

Pairs after restriction of gauges and addition of an extra equation;
orientation comparison by matching the augmented operators.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Topology
open scoped unitInterval
open Function (LeftInverse)

namespace Yamabe.TorusCap.EulerDegree

open Yamabe.Fredholm Yamabe.Gauge

section

/-!
## Split row algebra

A partial gauge fixing adds a row with values in V, the infinitesimal
quotient G/H. Gauges plus new-row variables total the same:
the split identification G ≃ V × H yields the **exchange** isomorphism
between augmented operator targets Y × G ≃ (Y × V) × H.

Also define the admissible rotations between quotient identifications.
-/

variable {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- Compactness shorthand for CLMs. -/
abbrev CompactOperator (f : A →L[ℝ] B) : Prop := IsCompactOperator f

namespace CompactOperator

variable {f g : A →L[ℝ] B}

theorem zero : CompactOperator (0 : A →L[ℝ] B) :=
  (isCompactOperator_zero : IsCompactOperator (0 : A → B))

theorem add (hf : CompactOperator f) (hg : CompactOperator g) : CompactOperator (f + g) :=
  IsCompactOperator.add hf hg

theorem smul (hf : CompactOperator f) (r : ℝ) : CompactOperator (r • f) :=
  IsCompactOperator.smul hf r

theorem pre (hf : CompactOperator f) (g : C →L[ℝ] A) : CompactOperator (f ∘L g) :=
  IsCompactOperator.comp_clm hf g

theorem post (hf : CompactOperator f) (g : B →L[ℝ] C) : CompactOperator (g ∘L f) :=
  IsCompactOperator.clm_comp hf g

theorem congr (hf : CompactOperator f) (h : ∀ x, g x = f x) : CompactOperator g :=
  (ContinuousLinearMap.ext h : g = f) ▸ hf

theorem prod {g : A →L[ℝ] C} (hf : CompactOperator f) (hg : CompactOperator g) : CompactOperator
    (f.prod g) :=
  ((hf.post (.inl ℝ B C)).add (hg.post (.inr ℝ B C))).congr fun _ =>
    Prod.ext (add_zero _).symm (zero_add _).symm

theorem finite [FiniteDimensional ℝ B] : CompactOperator f :=
  isCompactOperator_of_locallyCompactSpace_dom f

end CompactOperator

variable {T : Type*} {l : Filter T}

def retract (i : A →L[ℝ] B) : B →L[ℝ] A :=
  Classical.epsilon fun s => LeftInverse s i

variable {G H X Y V : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {i : H →L[ℝ] G} {p : G →L[ℝ] V} {s : G →L[ℝ] H}

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace V] in
theorem retract_left (h : SplitQuot i p) : LeftInverse (retract i) i :=
  Classical.epsilon_spec h.left

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace V] in
theorem split_zero (h : SplitQuot i p) (x : H) : p (i x) = 0 :=
  (h.exact _).mpr ⟨x, rfl⟩

theorem split_iso (h : SplitQuot i p) (hs : LeftInverse s i) :
    (p.prod s).IsInvertible := by
  apply ContinuousLinearMap.bijective_isInvertible_real
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have : s x = 0 := congrArg Prod.snd hx
    obtain ⟨y, rfl⟩ := (h.exact _).mp (congrArg Prod.fst hx)
    rw [hs] at this
    rw [this, map_zero]
  · rintro ⟨v, y⟩
    obtain ⟨x, rfl⟩ := h.surjective v
    exact ⟨x + i (y - s x), Prod.ext
      (show p (_ + _) = p x by rw [map_add, split_zero h, add_zero])
      (show s (_ + _) = y by rw [map_add, hs, add_sub_cancel])⟩

/-- The output identification. -/
def exchange (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : G →L[ℝ] V) (s : G →L[ℝ] H) :
    Y × G →L[ℝ] (Y × V) × H :=
  ((ContinuousLinearMap.fst ℝ Y G).prod (p ∘L .snd ..)).prod (s ∘L .snd ..)

theorem exchange_iso (h : SplitQuot i p) (hs : LeftInverse s i) :
    (exchange Y p s).IsInvertible := by
  apply ContinuousLinearMap.bijective_isInvertible_real
  exact (Equiv.prodAssoc Y V H).symm.bijective.comp
    (Function.bijective_id.prodMap (split_iso h hs).bijective)

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace Y] [CompleteSpace V] in
theorem tendsto_exchange
    {ps : T → G →L[ℝ] V} (hp : Tendsto ps l (𝓝 p))
    {ss : T → G →L[ℝ] H} (hs : Tendsto ss l (𝓝 s)) :
    Tendsto (fun t => exchange Y (ps t) (ss t)) l (𝓝 (exchange Y p s)) :=
  Tendsto.clmProdBlock
    (Tendsto.clmProdBlock tendsto_const_nhds (Tendsto.clmCompBlock hp tendsto_const_nhds))
    (Tendsto.clmCompBlock hs tendsto_const_nhds)

/-- Adjust B so that p B = R without changing s B. -/
def adjust (p : G →L[ℝ] V) (s : G →L[ℝ] H)
    (R : X →L[ℝ] V) (B : X →L[ℝ] G) : X →L[ℝ] G :=
  (p.prod s).inverse ∘L R.prod (s ∘L B)

variable {R : X →L[ℝ] V} {B₀ : X →L[ℝ] G}

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace V] in
theorem adjust_apply (x : X) :
    adjust p s R B₀ x = (p.prod s).inverse (R x, s (B₀ x)) := rfl

omit [CompleteSpace X] in
theorem adjust_fst (h : SplitQuot i p) (hs : LeftInverse s i) (x : X) :
    p (adjust p s R B₀ x) = R x :=
  congrArg Prod.fst ((split_iso h hs).self_apply_inverse (R x, s (B₀ x)))

omit [CompleteSpace X] in
theorem tendsto_adjust (h : SplitQuot i p) (hs : LeftInverse s i)
    {ps : T → G →L[ℝ] V} (hp : Tendsto ps l (𝓝 p))
    {Rs : T → X →L[ℝ] V} (hR : Tendsto Rs l (𝓝 R))
    {Bs : T → X →L[ℝ] G} (hB : Tendsto Bs l (𝓝 B₀)) :
    Tendsto (fun t => adjust (ps t) s (Rs t) (Bs t)) l (𝓝 (adjust p s R B₀)) := by
  have hcont := ((split_iso h hs).contDiffAt_map_inverse (n := 0)).continuousAt
  exact Tendsto.clmCompBlock
    (hcont.tendsto.comp (Tendsto.clmProdBlock hp tendsto_const_nhds))
    (Tendsto.clmProdBlock hR (Tendsto.clmCompBlock tendsto_const_nhds hB))

omit [CompleteSpace X] in
theorem adjust_compact (h : SplitQuot i p) (hs : LeftInverse s i) {L : G →L[ℝ] X}
    (hR : CompactOperator (R ∘L L - p)) (hB : CompactOperator (B₀ ∘L L - ContinuousLinearMap.id ..)) :
    CompactOperator (adjust p s R B₀ ∘L L - ContinuousLinearMap.id ..) := by
  apply ((hR.prod (hB.post s)).post (p.prod s).inverse).congr
  intro x
  change adjust p s R B₀ (L x) - x =
    (p.prod s).inverse (R (L x) - p x, s (B₀ (L x) - x))
  rw [map_sub s]
  change _ = (p.prod s).inverse ((R (L x), s (B₀ (L x))) - (p.prod s) x)
  rw [map_sub, (split_iso h hs).inverse_apply_self, adjust_apply]

/-- Compatible variation of quotient identification.
Relative to p one moves only by compact operators. -/
def Rotate (i : H →L[ℝ] G) (p q : G →L[ℝ] V) : Prop :=
  JoinedIn {r | SplitQuot i r ∧ CompactOperator (p - r)} p q

variable {q : G →L[ℝ] V}

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace V] in
theorem Rotate.refl (h : SplitQuot i p) : Rotate i p p :=
  JoinedIn.refl ⟨h, by simpa only [sub_self] using (CompactOperator.zero (A := G) (B := V))⟩

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace V] in
theorem Rotate.endpoint (h : Rotate i p q) : SplitQuot i q ∧ CompactOperator (p - q) :=
  have h' := JoinedIn.target_mem h
  h'

/-- Linear interpolation. -/
def slide (x y : A) (t : ℝ) : A := (1 - t) • x + t • y

theorem slide_zero (x y : A) : slide x y 0 = x := by simp [slide]

theorem slide_one (x y : A) : slide x y 1 = y := by simp [slide]

theorem slide_refl (x : A) (t : ℝ) : slide x x t = x := by
  rw [slide, ← add_smul, sub_add_cancel, one_smul]

theorem continuous_slide (x y : A) : Continuous (slide x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem slide_apply (x y : A →L[ℝ] B) (t : ℝ) (z : A) :
    slide x y t z = slide (x z) (y z) t := rfl

theorem map_slide (f : A →L[ℝ] B) (x y : A) (t : ℝ) :
    f (slide x y t) = slide (f x) (f y) t := by simp [slide]

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace V] in
theorem Rotate.of_segment
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, SplitQuot i (slide p q t))
    (hk : CompactOperator (q - p)) : Rotate i p q := by
  refine ⟨⟨⟨_, (continuous_slide p q).comp continuous_subtype_val⟩,
    slide_zero p q, slide_one p q⟩, fun t => ⟨h t t.property, ?_⟩⟩
  have : p - slide p q t = (-(t : ℝ)) • (q - p) := by
    rw [slide, sub_smul, one_smul, smul_sub, neg_smul, neg_smul]
    abel
  change CompactOperator (p - slide p q t)
  rw [this]
  exact hk.smul _

end

variable {G H X Y V : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {i : H →L[ℝ] G} {p p' : G →L[ℝ] V}
    {P P' : OperatorPair G X Y} {Q Q' : OperatorPair H X (Y × V)}
    {s s' : G →L[ℝ] H} {B B' : X →L[ℝ] G}

section

/-!
## Algebra of changing pairs

This treats both flagging (finite-dimensional added row)
and partial gauge fixing (possibly infinite-dimensional).

`Change i p P Q`: downstairs good pair P, upstairs pair Q, compatible
via split quotient `p : G → V`. The extra row R satisfies
`R P.L = p` modulo compact operators.

We can choose a downstairs admissible gauge row B with `p B = R`:
start with an arbitrary one and correct the p component.
Also choose a left inverse s to i. Such choices form a convex family.
The corresponding upstairs admissible gauge row is s B.
Now the augmented operators are literally isomorphic via `exchange`.

In particular Q is good and has the same index.
-/

def extra (Q : OperatorPair H X (Y × V)) : X →L[ℝ] V :=
  .comp (.snd ..) Q.D

/-- Q is obtained from P by exchanging some gauge conditions for
an extra equation, up to compact error. -/
structure Change (i : H →L[ℝ] G) (p : G →L[ℝ] V)
    (P : OperatorPair G X Y) (Q : OperatorPair H X (Y × V)) : Prop where
  good : P.IsFredholm
  split : SplitQuot i p
  gauge (x : H) : Q.L x = P.L (i x)
  fst (x : X) : (Q.D x).1 = P.D x
  residue : CompactOperator (extra Q ∘L P.L - p)

/-- A change together with choices realizing an isomorphism between
the augmented operators. -/
structure SplitComparison (i : H →L[ℝ] G) (p : G →L[ℝ] V)
    (P : OperatorPair G X Y) (Q : OperatorPair H X (Y × V))
    (s : G →L[ℝ] H) (B : X →L[ℝ] G) : Prop extends Change i p P Q where
  left : LeftInverse s i
  adm : P.Admissible B
  covers (x : X) : p (B x) = extra Q x

namespace Change

variable (c : Change i p P Q)
include c

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G] [CompleteSpace H] [CompleteSpace V] in
theorem compact : CompactOperator (Q.D ∘L Q.L) := by
  have h : CompactOperator (P.D ∘L P.L) := c.good.compact
  apply ((h.prod c.residue).pre i).congr
  intro x
  change Q.D (Q.L x) = (P.D (P.L (i x)), extra Q (P.L (i x)) - p (i x))
  rw [c.gauge, split_zero c.split, sub_zero]
  exact Prod.ext (c.fst _) rfl

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem move (h : SplitQuot i p' ∧ CompactOperator (p - p')) : Change i p' P Q :=
  { c with
    split := h.1
    residue := by
      have := c.residue.add h.2
      rwa [sub_add_sub_cancel] at this }

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem rotate (h : Rotate i p p') : Change i p' P Q :=
  c.move h.endpoint

omit [CompleteSpace Y] [CompleteSpace X] in
theorem stage (hs : LeftInverse s i) (hB : P.Admissible B) :
    SplitComparison i p P Q s (adjust p s (extra Q) B) where
  toChange := c
  left := hs
  adm := adjust_compact c.split hs c.residue hB
  covers x := adjust_fst c.split hs x

omit [CompleteSpace Y] [CompleteSpace X] in
theorem adjusted_left (hs : LeftInverse s i) (hB : P.IsLeftInverse B)
    (he : ∀ x, extra Q (P.L x) = p x) :
    P.IsLeftInverse (adjust p s (extra Q) B) := by
  intro x
  rw [adjust_apply, he, hB]
  exact (split_iso c.split hs).inverse_apply_self x

end Change

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem adm_up
    (hg : ∀ x, Q.L x = P.L (i x))
    (hs : LeftInverse s i) (hB : P.Admissible B) :
    Q.Admissible (s ∘L B) := by
  have hk : CompactOperator (B ∘L P.L - ContinuousLinearMap.id ..) := hB
  change CompactOperator ((s ∘L B) ∘L Q.L - ContinuousLinearMap.id ..)
  apply ((hk.pre i).post s).congr
  intro x
  change s (B (Q.L x)) - x = s (B (P.L (i x)) - i x)
  rw [hg, map_sub, hs]

namespace SplitComparison

variable (d : SplitComparison i p P Q s B)
include d

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem upAdm : Q.Admissible (s ∘L B) :=
  adm_up d.gauge d.left d.adm

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem upLeft (h : P.IsLeftInverse B) : Q.IsLeftInverse (s ∘L B) := by
  intro x
  change s (B (Q.L x)) = x
  rw [d.gauge, h, d.left]

omit [CompleteSpace X] in
theorem iso : (exchange Y p s).IsInvertible :=
  exchange_iso d.split d.left

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem square (x : X) :
    Q.augment (s ∘L B) x = exchange Y p s (P.augment B x) :=
  Prod.ext (Prod.ext (d.fst x) (d.covers x).symm) rfl

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
theorem interpolate (d' : SplitComparison i p P Q s' B') (t : ℝ) :
    SplitComparison i p P Q (slide s s' t) (slide B B' t) where
  toChange := d.toChange
  left x := by rw [slide_apply, d.left, d'.left, slide_refl]
  adm := d.adm.mix d'.adm t
  covers x := by rw [slide_apply, map_slide, d.covers, d'.covers, slide_refl]

end SplitComparison

variable {x : X ≃L[ℝ] X} {y : Y ≃L[ℝ] Y} {v : V ≃L[ℝ] V}
    {g : G ≃L[ℝ] G} {h : H ≃L[ℝ] H}

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
/-- Given compatible pair isomorphisms, we can choose compatible
rows and retractions. -/
theorem SplitComparison.push (d : SplitComparison i p P Q s B) (c' : Change i p' P' Q')
    (down : P.Iso P' x y g) (up : Q.Iso Q' x (y.prodCongr v) h)
    (hi : ∀ z, i (h z) = g (i z))
    (hp : ∀ z, p' (g z) = v (p z)) :
    ∃ s' B', SplitComparison i p' P' Q' s' B' ∧
      (∀ z, s' (g z) = h (s z)) ∧
      (∀ z, B' (x z) = g (B z)) := by
  have es := OperatorPair.push_apply_apply g h s
  have eB := OperatorPair.push_apply_apply x g B
  refine ⟨_, _, ⟨c', ?_, down.admissible_push d.adm, ?_⟩, es, eB⟩
  · intro z
    obtain ⟨z, rfl⟩ := h.surjective z
    rw [hi, es, d.left]
  · intro z
    obtain ⟨z, rfl⟩ := x.surjective z
    rw [eB, hp, d.covers]
    have e := congrArg Prod.snd (up.eqn z)
    exact e.symm

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace Y] [CompleteSpace V] in
theorem exchange_intertwines (y : Y ≃L[ℝ] Y)
    (hp : ∀ z, p' (g z) = v (p z)) (hs : ∀ z, s' (g z) = h (s z)) :
    ((y.prodCongr v).toContinuousLinearMap.prodMap h).comp (exchange Y p s) =
      (exchange Y p' s').comp (y.toContinuousLinearMap.prodMap g) :=
  ContinuousLinearMap.ext fun z =>
    Prod.ext (Prod.ext rfl (hp z.2).symm) (hs z.2).symm

open ContinuousLinearMap

omit [CompleteSpace X] in
theorem SplitComparison.quasi (d : SplitComparison i p P Q s B) :
    (P.augment B).IsQuasiIso (Q.augment (s ∘L B)) (.id ..) (exchange Y p s) :=
  .of_bijective Function.bijective_id d.iso.bijective d.square

/-- Standard choice of gauge row. -/
def standard (i : H →L[ℝ] G) (p : G →L[ℝ] V)
    (P : OperatorPair G X Y) (Q : OperatorPair H X (Y × V)) : X →L[ℝ] G :=
  adjust p (retract i) (extra Q) P.gaugeFixing

namespace Change

variable (c : Change i p P Q)
include c

omit [CompleteSpace Y] [CompleteSpace X] in
theorem std : SplitComparison i p P Q (retract i) (standard i p P Q) :=
  c.stage (retract_left c.split) c.good.fix

omit [CompleteSpace Y] [CompleteSpace X] in
theorem exists_stage : ∃ s B, SplitComparison i p P Q s B :=
  ⟨_, _, c.std⟩

theorem isFredholm_lift : Q.IsFredholm := by
  obtain ⟨s, B, d⟩ := c.exists_stage
  exact ⟨c.compact, _, d.upAdm, d.quasi.isFredholm_iff.mp (c.good.augmentation_fredholm d.adm)⟩

theorem index : Q.index = P.index := by
  obtain ⟨s, B, d⟩ := c.exists_stage
  rw [← c.good.index_augment d.adm, d.quasi.index_eq, c.isFredholm_lift.index_augment d.upAdm]

omit [CompleteSpace Y] [CompleteSpace X] in
theorem tendsto_standard
    {T : Type} {l : Filter T} {ps : T → G →L[ℝ] V}
    {Ps : T → OperatorPair G X Y} {Qs : T → OperatorPair H X (Y × V)}
    (hp : Tendsto ps l (𝓝 p))
    (hP : Tendsto Ps l (𝓝 P)) (hQ : Tendsto Qs l (𝓝 Q)) :
    Tendsto (fun t => standard i (ps t) (Ps t) (Qs t)) l (𝓝 (standard i p P Q)) :=
  tendsto_adjust c.split (retract_left c.split) hp
    (Tendsto.clmCompBlock tendsto_const_nhds (OperatorPair.tendsto_iff.mp hQ).2)
    (c.good.continuousAt_gaugeFixing.tendsto.comp hP)

end Change

/-! ### Changing gauges without adding an equation -/

private theorem inclusion_index [FiniteDimensional ℝ V] (h : SplitQuot i p) :
    i.IsFredholm ∧ i.index = -(Module.finrank ℝ V : ℤ) := by
  obtain ⟨s, hs⟩ := h.left
  have qi : i.IsQuasiIso (inr ℝ V H) (.id ..) (p.prod s) :=
    .of_bijective Function.bijective_id (split_iso h hs).bijective fun z =>
      Prod.ext (split_zero h z).symm (hs z).symm
  rw [qi.index_eq, index_inr]
  exact ⟨qi.isFredholm_iff.mpr isFredholm_inr, rfl⟩

theorem pull_index [FiniteDimensional ℝ V] (h : SplitQuot i p) (hp : P.IsFredholm)
    {R : OperatorPair H X Y} (hl : R.L = P.L ∘L i) (hd : R.D = P.D) :
    R.IsFredholm ∧ R.index = P.index + Module.finrank ℝ V := by
  obtain ⟨B, hB, hf⟩ := hp.exists_fredholm_augmentation
  obtain ⟨hi, idx⟩ := inclusion_index h
  have hf₁ : (B ∘L P.L).IsFredholm :=
    isFredholm_id.of_compact_sub hB
  have eq : B ∘L R.L = (B ∘L P.L) ∘L i := by rw [hl]; rfl
  have hf₂ : (B ∘L R.L).IsFredholm := by rw [eq]; exact hf₁.comp hi
  have hr : R.IsFredholm := by
    apply OperatorPair.isFredholm_of_row _ hf₂
    · rw [hd]
      exact hf
    · rw [hd, hl]
      have : CompactOperator (P.D ∘L P.L) := hp.compact
      exact this.pre i
  refine ⟨hr, ?_⟩
  rw [hr.index_of_row hf₂, hp.index_of_row hf₁, eq, hd, hf₁.index_comp hi, idx]
  abel

end

section

/-!
## Orientation comparison for pairs

The pair orientation is defined via any admissible augmentation.
So the algebraic isomorphism of augmented operators constructed in
`Change` determines a sign isomorphism.

* Continuous on the valid data by operator and pair theory.
* The choices form convex sets; continuity gives independence.
* Also unchanged on rotating the fixed identification p.
* Natural for compatible pair isomorphisms, by choosing
  compatible augmentations.
-/

/-- Orientation comparison, made with specific choices of retraction and
gauge row. -/
@[irreducible]
def turn (p : G →L[ℝ] V) (P : OperatorPair G X Y) (Q : OperatorPair H X (Y × V))
    (s : G →L[ℝ] H) (B : X →L[ℝ] G) : P.Orientation →ₛ Q.Orientation :=
  (P.viaRow B).trans <|
    (DetOrientation.map _ _ (.id ..) (exchange Y p s)).trans (Q.viaRow (s ∘L B)).symm

/-- Orientation comparison. -/
@[irreducible]
def swap (i : H →L[ℝ] G) (p : G →L[ℝ] V)
    (P : OperatorPair G X Y) (Q : OperatorPair H X (Y × V)) : P.Orientation →ₛ Q.Orientation :=
  turn p P Q (retract i) (standard i p P Q)

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V] in
private theorem via_turn (o : P.Orientation) :
    Q.viaRow (s ∘L B) (turn p P Q s B o) =
      DetOrientation.map _ _ (.id ..) (exchange Y p s) (P.viaRow B o) := by
  rw [turn, SignEquiv.trans_apply, SignEquiv.trans_apply, SignEquiv.apply_symm_apply]

variable {T : Type} {l : Filter T}

private theorem plim_eq {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (f : T → P.Orientation) (h : ∀ t, PairOrientationLimit (𝓝 t) (fun _ => P) f P (f t)) (a b : T) :
    f a = f b := by
  have hf : OperatorPair.orientationBundle.ContinuousSection (fun _ => P) f := h
  have hc : OperatorPair.orientationBundle.ContinuousSection (fun _ : T => P) (fun _ => f a) :=
    fun _ => pairOrientationLimit_const (h a).admissible _ _
  exact congrFun (hc.eq hf (i := a) rfl) b

variable {ps : T → G →L[ℝ] V}
    {Ps : T → OperatorPair G X Y} {Qs : T → OperatorPair H X (Y × V)}
    {os : ∀ t, (Ps t).Orientation} {o : P.Orientation}

theorem SplitComparison.plim_turn (d : SplitComparison i p P Q s B)
    {ss : T → G →L[ℝ] H} {Bs : T → X →L[ℝ] G}
    (hp : Tendsto ps l (𝓝 p))
    (ho : PairOrientationLimit l Ps os P o)
    (hq : Tendsto Qs l (𝓝 Q))
    (hs : Tendsto ss l (𝓝 s))
    (hb : Tendsto Bs l (𝓝 B))
    (ev : ∀ᶠ t in l, SplitComparison i (ps t) (Ps t) (Qs t) (ss t) (Bs t)) :
    PairOrientationLimit l Qs (fun t => turn (ps t) (Ps t) (Qs t) (ss t) (Bs t) (os t))
      Q (turn p P Q s B o) := by
  have ddown := ho.via hb d.adm (ev.mono fun _ ht => ht.adm)
  have hrow := Tendsto.clmCompBlock hs hb
  have dup := ddown.map (OperatorPair.tendsto_augment hq hrow)
    tendsto_const_nhds (tendsto_exchange hp hs) d.quasi (ev.mono fun _ ht => ht.quasi)
  unfold turn
  exact pairOrientationLimit_via_symm hq d.toChange.isFredholm_lift (ev.mono fun _ ht => ht.toChange.isFredholm_lift)
    hrow d.upAdm (ev.mono fun _ ht => ht.upAdm) dup

theorem Change.plim_swap (c : Change i p P Q)
    (hp : Tendsto ps l (𝓝 p))
    (ho : PairOrientationLimit l Ps os P o)
    (hq : Tendsto Qs l (𝓝 Q))
    (ev : ∀ᶠ t in l, Change i (ps t) (Ps t) (Qs t)) :
    PairOrientationLimit l Qs (fun t => swap i (ps t) (Ps t) (Qs t) (os t))
      Q (swap i p P Q o) := by
  unfold swap
  exact c.std.plim_turn hp ho hq tendsto_const_nhds
    (c.tendsto_standard hp ho.tends hq)
    (ev.mono fun _ ht => ht.std)

theorem SplitComparison.turn_eq (d : SplitComparison i p P Q s B)
    (d' : SplitComparison i p P Q s' B') :
    turn p P Q s B = turn p P Q s' B' := by
  refine SignEquiv.ext fun o => ?_
  have e := plim_eq
    (fun t => turn p P Q (slide s s' t) (slide B B' t) o)
    (fun t => (d.interpolate d' t).plim_turn
      tendsto_const_nhds (pairOrientationLimit_const d.good _ _) tendsto_const_nhds
      ((continuous_slide s s').tendsto t) ((continuous_slide B B').tendsto t)
      (Eventually.of_forall (d.interpolate d'))) 0 1
  simpa only [slide_zero, slide_one] using e

theorem SplitComparison.via_swap (d : SplitComparison i p P Q s B) (o : P.Orientation) :
    Q.viaRow (s ∘L B) (swap i p P Q o) =
      DetOrientation.map _ _ (.id ..) (exchange Y p s) (P.viaRow B o) := by
  rw [swap, d.toChange.std.turn_eq d, via_turn]

theorem Change.swap_rotate (c : Change i p P Q) (h : Rotate i p p') :
    swap i p P Q = swap i p' P Q := by
  obtain ⟨γ, hγ⟩ := h
  have hd (t : I) : Change i (γ t) P Q := c.move (hγ t)
  refine SignEquiv.ext fun o => ?_
  have e := plim_eq
    (fun t => swap i (γ t) P Q o)
    (fun t => (hd t).plim_swap (γ.continuous.tendsto t)
      (pairOrientationLimit_const c.good _ _) tendsto_const_nhds (Eventually.of_forall hd)) 0 1
  simpa only [γ.source, γ.target] using e

variable {x : X ≃L[ℝ] X} {y : Y ≃L[ℝ] Y}
    {g : G ≃L[ℝ] G} {h : H ≃L[ℝ] H} {v : V ≃L[ℝ] V}

theorem Change.natural
    (c : Change i p P Q) (c' : Change i p' P' Q')
    (down : P.Iso P' x y g) (up : Q.Iso Q' x (y.prodCongr v) h)
    (hi : ∀ z, i (h z) = g (i z)) (hp : ∀ z, p' (g z) = v (p z)) (o : P.Orientation) :
    Q.isoTransport Q' x (y.prodCongr v) h (swap i p P Q o) =
      swap i p' P' Q' (P.isoTransport P' x y g o) := by
  obtain ⟨s, B, d⟩ := c.exists_stage
  obtain ⟨s', B', d', es, eB⟩ := d.push c' down up hi hp
  have eup (z) : (s' ∘L B') (x z) = h ((s ∘L B) z) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eB, es]
  apply (Q'.viaRow (s' ∘L B')).injective
  rw [up.isoTransport_viaRow c.isFredholm_lift d.upAdm eup, d.via_swap,
    d'.via_swap, down.isoTransport_viaRow c.good d.adm eB,
    ← DetOrientation.map_comp d.quasi (up.isQuasi_augment eup),
    ← DetOrientation.map_comp (down.isQuasi_augment eB) d'.quasi,
    exchange_intertwines y hp es]
  rfl

theorem Change.natural_rotate
    (c : Change i p P Q) (c' : Change i p P' Q')
    (down : P.Iso P' x y g) (up : Q.Iso Q' x (y.prodCongr v) h)
    (hi : ∀ z, i (h z) = g (i z))
    (r : ∃ q, Rotate i p q ∧ ∀ z, q (g z) = v (p z)) (o : P.Orientation) :
    Q.isoTransport Q' x (y.prodCongr v) h (swap i p P Q o) =
      swap i p P' Q' (P.isoTransport P' x y g o) := by
  obtain ⟨q, hr, hq⟩ := r
  rw [c'.swap_rotate hr]
  exact c.natural (c'.rotate hr) down up hi hq o

end

section

/-!
## Compatibility with quasiisomorphisms

Between the pair with the extra row and the original pair, the
identity on X and projection on equations define a comparison.
For free pairs, if the vertical derivative is compatible with the
fixed identification p, this is a quasiisomorphism; moreover its
map on orientations agrees with the one used everywhere to compare
the orientations of the problems.

Indeed we may assume the vertical derivative equals p; choose a
stage as in the orientation comparison, now using rows which are
actual left inverses. On the augmented operators the comparison is
now represented by a genuine isomorphism, the very one used by the
orientation comparison.
-/

omit [CompleteSpace X] in
private theorem SplitComparison.augments (d : SplitComparison i p P Q s B)
    (hp : P.Free) (hq : Q.Free) (hb : P.IsLeftInverse B) :
    Q.Augments P (.id ..) (.fst ..) (s ∘L B) B
      (.id ..) (exchange Y p s).inverse where
  gauge z := ⟨i z, (d.gauge z).symm⟩
  square z := (d.fst z).symm
  src := hq
  tgt := hp
  left := d.upLeft hb
  right := hb
  square_augment x := by rw [d.square, d.iso.inverse_apply_self]; rfl
  ker x _ := ⟨0, by rw [map_zero, sub_self]⟩
  cok y := by
    have h := congrArg Prod.fst <| congrArg Prod.fst <|
      d.iso.self_apply_inverse (y, 0)
    exact ⟨0, (map_zero _).trans (sub_eq_zero.mpr h.symm).symm⟩

private theorem SplitComparison.agree (d : SplitComparison i p P Q s B)
    (hp : P.Free) (hq : Q.Free) (hb : P.IsLeftInverse B) (o : P.Orientation) :
    Q.QuasiIso P (.id ..) (.fst ..) ∧
      Q.quasiTransport P (.id ..) (.fst ..) (swap i p P Q o) = o := by
  have ha := d.augments hp hq hb
  have hback : (Q.augment (s ∘L B)).IsQuasiIso (P.augment B)
      (.id ..) (exchange Y p s).inverse :=
    .of_bijective Function.bijective_id d.iso.inverse.bijective ha.square_augment
  have q := ha.quasi_iff.mp hback
  refine ⟨q, (P.viaRow B).injective ?_⟩
  rw [← ha.quasiTransport_viaRow q, d.via_swap,
    ← DetOrientation.map_comp d.quasi hback, d.iso.inverse_comp_self]
  exact DetOrientation.map_refl _ _

theorem Change.agree (c : Change i p P Q)
    (hp : P.Free) (hq : Q.Free) (rot : Rotate i p (extra Q ∘L P.L)) (o : P.Orientation) :
    Q.QuasiIso P (.id ..) (.fst ..) ∧
      Q.quasiTransport P (.id ..) (.fst ..) (swap i p P Q o) = o := by
  rw [c.swap_rotate rot]
  have e := c.rotate rot
  obtain ⟨s, hs⟩ := e.split.left
  exact (e.stage hs hp.lift.adm).agree hp hq
    (e.adjusted_left hs hp.lift (fun _ => rfl)) o

end

end Yamabe.TorusCap.EulerDegree

end

end OAI

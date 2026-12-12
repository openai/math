module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.PatternOps

/-!
# Closure under finite pp

Cf. Schanuel.DiskDiagram (related predicates closed under pp). Here arbitrary primes,
general exact gradings, macroscopic contexts, and closure **in flattened syntax**.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open LimitStates
variable {ι : Type} [Digit] {S : Scale ι}
  {Γ : Type*} {C : Γ → LabelOperators S} {Leaf : Palette C}

namespace PP

variable {X Y Z : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
  [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [S.Narrow Z]

variable {a a' : ∀ g, (C g).Obj X} {b : ∀ g, (C g).Obj Y}

lemma congr (ha : PP C Leaf a) (e : ∀ g, a g = a' g) : PP C Leaf a' :=
  (funext e : a = a') ▸ ha

lemma base (ha : Leaf X a) : PP C Leaf a :=
  .intro Unit (fun _ => X) (fun _ => a) (fun _ => ha) _
    (fun g => (Pattern.lift_single (C g) (a g)).symm)

lemma lift (p : ∀ i, Pattern (X i) (Y i)) (ha : PP C Leaf a) :
    PP C Leaf (fun g => Pattern.lift (C g) p (a g)) := by
  obtain ⟨J, T, d, hd, q, ha⟩ := ha
  refine .intro J T d hd (fun i => (p i).comp (q i)) (fun g => ?_)
  rw [Pattern.lift_comp, ha]

lemma gradeQ (e : ∀ i, X i ≃ Y i × Z i) (h : ∀ i, GoodChart (e i)) (ha : PP C Leaf a) :
    PP C Leaf (fun g => (C g).gradeQ e h (a g)) :=
  (ha.lift (fun i => .quotient (h i))).congr fun g => Pattern.lift_quotient (C g) e h (a g)

lemma gradeK (e : ∀ i, X i ≃ Y i × Z i) (h : ∀ i, GoodChart (e i)) (ha : PP C Leaf a) :
    PP C Leaf (fun g => (C g).gradeK e h (a g)) :=
  (ha.lift (fun i => .kernel (h i))).congr fun g => Pattern.lift_kernel (C g) e h (a g)

lemma run (e : ∀ i, X i ≃+ Y i) (ha : PP C Leaf a) :
    PP C Leaf (fun g => (C g).run e (a g)) :=
  (ha.lift (fun i => .iso (e i))).congr fun g => Pattern.lift_iso (C g) e (a g)

/-- Packaged leaf. -/
structure Entry (Leaf : Palette C) where
  X : ι → Type
  [alpha : ∀ i, Alphabet (X i)]
  [group : ∀ i, AddCommGroup (X i)]
  [width : S.Narrow X]
  a : ∀ g, (C g).Obj X
  valid : Leaf X a

attribute [instance] Entry.alpha Entry.group Entry.width

lemma openList :
    PP C Leaf a ↔ ∃ (J : Type) (_ : Finite J) (d : J → Entry Leaf)
      (p : ∀ i, Pattern (∀ j, (d j).X i) (X i)),
      ∀ g, a g = Pattern.lift (C g) p ((C g).packPi fun j => (d j).a g) := by
  constructor
  · rintro ⟨J, T, d, hd, p, ha⟩
    exact ⟨J, inferInstance, (fun j => ⟨T j, d j, hd j⟩), p, ha⟩
  · rintro ⟨J, _, d, p, ha⟩
    exact .intro J _ _ (fun j => (d j).valid) p ha

lemma pack (ha : PP C Leaf a) (hb : PP C Leaf b) :
    PP C Leaf (fun g => (C g).pack (a g) (b g)) := by
  rw [openList] at ha hb ⊢
  obtain ⟨J, _, d, p, ha⟩ := ha
  obtain ⟨K, _, f, r, hb⟩ := hb
  let u := Sum.elim d f
  refine ⟨J ⊕ K, inferInstance, u, (fun i => .append (fun j => (u j).X i) (p i) (r i)),
    fun g => ?_⟩
  rw [ha g, hb g]
  exact (Pattern.lift_append (C g) (fun j => (u j).X) p r (fun j => (u j).a g)).symm

section

variable {J : Type} [Finite J]
variable {U : J → ι → Type}
  [∀ j i, Alphabet (U j i)] [∀ j i, AddCommGroup (U j i)] [∀ j, S.Narrow (U j)]

lemma packPi {a : ∀ j g, (C g).Obj (U j)} (ha : ∀ j, PP C Leaf (a j)) :
    PP C Leaf (fun g => (C g).packPi (fun j => a j g)) := by
  choose K fin d p h using fun j => openList.mp (ha j)
  let u (s : Sigma K) := d s.1 s.2
  refine openList.mpr ⟨_, inferInstance, u, (fun i => .gather (fun s => (u s).X i)
    (fun j => p j i)), fun g => ?_⟩
  simp_rw [h]
  exact (Pattern.lift_gather (C g) (fun s => (u s).X) p (fun s => (u s).a g)).symm

end

lemma subst {L : Palette C}
    (h : ∀ (T : ι → Type) [∀ i, Alphabet (T i)] [∀ i, AddCommGroup (T i)]
      [S.Narrow T] c, Leaf T c → PP C L c)
    (ha : PP C Leaf a) : PP C L a := by
  obtain ⟨_, _, d, hd, p, ha⟩ := ha
  exact ((packPi (fun j => h _ (d j) (hd j))).lift p).congr (fun g => (ha g).symm)

lemma reindex {Δ : Type*} (r : Δ → Γ) {L : Palette (fun g => C (r g))}
    (h : ∀ (T : ι → Type) [∀ i, Alphabet (T i)] [∀ i, AddCommGroup (T i)]
      [S.Narrow T] c, Leaf T c → PP (fun g => C (r g)) L (fun g => c (r g)))
    (ha : PP C Leaf a) : PP (fun g => C (r g)) L (fun g => a (r g)) := by
  obtain ⟨_, _, d, hd, p, ha⟩ := ha
  exact ((packPi (fun j => h _ (d j) (hd j))).lift p).congr (fun g => (ha (r g)).symm)

/-! ### Some derived operations -/

lemma boxQ (f : ∀ i, X i →+ Y i) (ha : PP C Leaf a) (hb : PP C Leaf b) :
    PP C Leaf (fun g => (C g).boxQ f (a g) (b g)) :=
  (ha.pack hb).gradeQ _ (fun i => LabelOperators.mix_good (f i))

lemma boxK (f : ∀ i, X i →+ Y i) (ha : PP C Leaf a) (hb : PP C Leaf b) :
    PP C Leaf (fun g => (C g).boxK f (a g) (b g)) :=
  (ha.pack hb).gradeK _ (fun i => LabelOperators.mix_good (f i))

lemma inf (ha : PP C Leaf a) (ha' : PP C Leaf a') :
    PP C Leaf (fun g => a g ⊓ a' g) :=
  ha.boxQ _ ha'

lemma sup (ha : PP C Leaf a) (ha' : PP C Leaf a') :
    PP C Leaf (fun g => a g ⊔ a' g) :=
  ha.boxK _ ha'

lemma forward (f : ∀ i, X i →+ Y i) (ha : PP C Leaf a)
    (top : PP C Leaf (fun g => (⊤ : (C g).Obj Y))) :
    PP C Leaf (fun g => (C g).forward f (a g)) :=
  ha.boxQ f top

lemma back (f : ∀ i, X i →+ Y i) (hb : PP C Leaf b)
    (bot : PP C Leaf (fun g => (⊥ : (C g).Obj X))) :
    PP C Leaf (fun g => (C g).back f (b g)) :=
  bot.boxK f hb

lemma forward_surjective (f : ∀ i, X i →+ Y i) (hf : ∀ i, Function.Surjective (f i))
    (ha : PP C Leaf a) :
    PP C Leaf (fun g => (C g).forward f (a g)) := by
  choose e he h using fun i => exists_outChart (f i) (hf i)
  apply (ha.gradeQ e he).congr
  intro g
  rw [LabelOperators.gradeQ_eq, funext h]

lemma back_injective (f : ∀ i, X i →+ Y i) (hf : ∀ i, Function.Injective (f i))
    (hb : PP C Leaf b) :
    PP C Leaf (fun g => (C g).back f (b g)) := by
  choose e he h using fun i => exists_inChart (f i) (hf i)
  apply (hb.gradeK e he).congr
  intro g
  rw [LabelOperators.gradeK_eq, funext h]

end PP

/-! ### Some literal operations on patterns (no macro limit) -/

namespace Pattern

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
variable {X Y Z W : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

/-- Change source labeling. -/
def pre (p : Pattern X Y) (e : Z ≃+ X) : Pattern Z Y where
  L := p.L
  B := p.B
  R := p.R
  left := e.toEquiv.trans p.left
  right := p.right
  good_right := p.good_right
  good_left := by
    constructor
    · simp [p.good_left.zero]
    · simp [p.good_left.add]
    · simp [p.good_left.translate]

/-- Change target labeling. -/
def post (p : Pattern X Y) (e : Y ≃+ Z) : Pattern X Z where
  L := p.L
  B := p.B
  R := p.R
  left := p.left
  right := p.right.trans (e.toEquiv.prodCongr (.refl _))
  good_left := p.good_left
  good_right := by
    constructor
    · apply Prod.ext <;> simp [p.good_right.zero]
    · simp [p.good_right.add]
    · simp [p.good_right.translate]

variable {A : Arena}

lemma eval_pre (p : Pattern X Y) (e : Z ≃+ X) (x : A Z) :
    (p.pre e).eval x = p.eval (run e.toEquiv x) := by
  unfold eval gradeK
  rw [← run_seq]
  rfl

variable [GradeLaw]

lemma eval_post (p : Pattern X Y) (e : Y ≃+ Z) (x : A X) :
    (p.post e).eval x = run e.toEquiv (p.eval x) := by
  unfold eval
  rw [← gradeQ_run p.right (p.right.trans (e.toEquiv.prodCongr (.refl _)))
    (.refl _) e.toEquiv (.refl _) (by intro; simp), run_id (gradeK _ x)]
  rfl

lemma eval_quotient [Alphabet X] [Alphabet Z] {e : X ≃ Y × Z}
    (h : GoodChart e) (x : A X) :
    (quotient h).eval x = gradeQ e x :=
  congrArg (gradeQ e) (gradeK_allK x)

lemma eval_kernel [Alphabet Y] [Alphabet Z] {e : X ≃ Y × Z}
    (h : GoodChart e) (x : A X) :
    (kernel h).eval x = gradeK e x :=
  gradeQ_allQ _

lemma eval_prod (p : Pattern X Y) (r : Pattern Z W) (x : A X) (z : A Z) :
    (p.prod r).eval (x ⊠ z) = p.eval x ⊠ r.eval z := by
  unfold eval
  rw [← gradeQ_zip, ← gradeK_zip]
  rfl

end Pattern

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

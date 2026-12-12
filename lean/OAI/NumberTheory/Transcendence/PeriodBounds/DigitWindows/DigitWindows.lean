module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RibbonGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Grade

/-!
# Taking digit windows of LimitStates objects: definitions

Working on **all** widths (no finiteness assumption on normalized width).
Compare Schanuel.Register.Grading for dyadic widths shared across wires.
Here the base, widths and eventual relations have to be more flexible.
We patch on the **source** side of the cut to leverage the grading API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open DigitWindows Filter

def DigitBand.retag [Digit] {I : Type} [Finite I] {A : Arena} {X : DigitBand I}
    (Y : DigitBand I) (x : A (Labels X)) : A (Labels Y) := by
  classical
  exact if h : X = Y then h ▸ x else A.anchor _ 0

lemma DigitBand.retag_self [Digit] {I : Type} [Finite I] {A : Arena} {X : DigitBand I}
    (x : A (Labels X)) : DigitBand.retag X x = x := dite_eq_left rfl

/-- Away from matching widths, replace X with an auxiliary ribbon. -/
def DigitBand.matchTo {I : Type} (X L H : DigitBand I) : DigitBand I := by
  classical
  exact if X.Widths L H then X else
    fun i => ⟨0, ((L i).len + (H i).len : ℕ), Int.natCast_nonneg _⟩

lemma DigitBand.match_widths {I : Type} (X L H : DigitBand I) : (X.matchTo L H).Widths L H := by
  unfold matchTo
  split
  · assumption
  · intro i
    simp only [Region.len, sub_zero, Int.toNat_natCast]

lemma DigitBand.match_eq {I : Type} {X L H : DigitBand I} (p : X.Widths L H) :
    X.matchTo L H = X :=
  ite_eq_left p

namespace LimitStates

variable {ι : Type*} [Digit] {B : Batch ι} {I : Type} [Finite I]
  {X Y : ι → DigitBand I}

abbrev MDeckRaw (B : Batch ι) (X : ι → DigitBand I) :=
  Raw B (fun i => Labels (X i))

abbrev MDeck [Arena.Facts] (B : Batch ι) (X : ι → DigitBand I) :=
  Obj B (fun i => Labels (X i))

namespace Raw

def retag (Y : ι → DigitBand I) (x : MDeckRaw B X) : MDeckRaw B Y :=
  fun i => DigitBand.retag _ (x i)

lemma D_retag (h : ∀ᶠ i in B.U, X i = Y i) (x y : MDeckRaw B X) :
    D (retag Y x) (retag Y y) = D x y := by
  refine B.eval_congr ?_
  filter_upwards [h] with i hi
  dsimp only [retag]
  beta_reduce
  rw [← hi]
  simp only [DigitBand.retag_self]

lemma Live.retag (h : ∀ᶠ i in B.U, X i = Y i)
    {x : MDeckRaw B X} (hx : x.Live) : (retag Y x).Live := by
  refine ⟨?_, (D_retag h x x).trans hx.self_id, ?_⟩
  · obtain ⟨l,u,hx⟩ := hx.bounded
    refine ⟨l,u,?_⟩
    filter_upwards [h,hx] with i hi hi'
    dsimp only [Raw.retag]
    beta_reduce
    rw [← hi]
    simpa only [DigitBand.retag_self]
  · rw [← hx.self_neg]
    refine B.eval_congr ?_
    filter_upwards [h] with i hi
    dsimp only [Raw.retag]
    beta_reduce
    rw [← hi]
    simp only [DigitBand.retag_self]

end Raw

variable [Arena.Facts]

def Obj.retag (Y : ι → DigitBand I) (a : MDeck B X) : MDeck B Y :=
  (a.rep.retag Y).obj

lemma Raw.Shows.retag (h : ∀ᶠ i in B.U, X i = Y i) {x : MDeckRaw B X}
    {a : MDeck B X} (hx : x.Shows a) :
    (x.retag Y).Shows (a.retag Y) :=
  (a.live_rep.retag h).shows.congr (hx.live.retag h)
    ⟨(D_retag h _ _).trans (hx.tie a.shows).le, (D_retag h _ _).trans (hx.tie a.shows).ge⟩

namespace Obj
section
variable (h : ∀ᶠ i in B.U, X i = Y i)
include h

lemma length_retag (a : MDeck B X) : (a.retag Y).length = a.length := by
  rw [← (a.shows.retag h).length_eq, ← a.shows.length_eq]
  refine B.eval_congr ?_
  filter_upwards [h] with i hi
  dsimp only [Raw.retag]
  rw [← hi]
  simp only [DigitBand.retag_self]

lemma D_retag (a b : MDeck B X) : (a.retag Y).D (b.retag Y) = a.D b := by
  rw [← (a.shows.retag h).D_eq (b.shows.retag h), ← a.shows.D_eq b.shows]
  exact Raw.D_retag h _ _

lemma map_retag (a : MDeck B X) :
    Map (fun i => down (X i) (Y i)) a (a.retag Y) := by
  let d i := down (X i) (Y i)
  have q : B.QuasiAdditive (fun i => d i) := .addHom _
  rw [map_iff q, ← a.shows.defect_eq (a.shows.retag h) q, ← a.live_rep.self_id]
  refine B.eval_congr ?_
  filter_upwards [h] with i hi
  dsimp only [d, Raw.retag]
  beta_reduce
  rw [← hi]
  simp only [DigitBand.retag_self, down_self]
  rfl

lemma map_from_retag (a : MDeck B X) :
    Map (fun i => down (Y i) (X i)) (a.retag Y) a := by
  let d i := down (Y i) (X i)
  have q : B.QuasiAdditive (fun i => d i) := .addHom _
  rw [map_iff q, ← (a.shows.retag h).defect_eq a.shows q, ← a.live_rep.self_id]
  refine B.eval_congr ?_
  filter_upwards [h] with i hi
  dsimp only [d, Raw.retag]
  beta_reduce
  rw [← hi]
  simp only [DigitBand.retag_self, down_self]
  rfl

lemma retag_anchor (t : ℝ) : (anchor B (fun i => Labels (X i)) t).retag Y = anchor B _ t := by
  let hx := (Raw.shows_anchor B (fun i => Labels (X i)) t).retag h
  have hy := hx.congr_eventually (y := Raw.anchor B _ t) (by
    filter_upwards [h] with i hi
    dsimp only [Raw.anchor, Raw.retag]
    beta_reduce
    rw [← hi]
    simp only [DigitBand.retag_self])
  exact hy.unique (Raw.shows_anchor ..) rfl

lemma retag_shift (a : MDeck B X) (s : ℝ) :
    (a.shift s).retag Y = (a.retag Y).shift s := by
  refine (((a.shows.shift s).retag h).congr_eventually ?_).unique ((a.shows.retag h).shift s) rfl
  filter_upwards [h] with i hi
  dsimp only [Raw.retag, Raw.shift]
  rw [← hi]
  simp only [DigitBand.retag_self]

end

lemma retag_self (a : MDeck B X) : a.retag X = a :=
  (a.shows.retag (.of_forall fun _ => rfl)).unique a.shows
    (funext fun _ => DigitBand.retag_self _)

/-! ## Digit operations -/

/-- Low-digit quotient, characterized by arrows out.
Only specified when eventually no longer (coordinatewise). -/
def lowBits (Y : ι → DigitBand I) (a : MDeck B X) : MDeck B Y :=
  Function.invFun Set.Iic {b | Map (fun i => down (X i) (Y i)) a b}

/-- High-digit kernel, characterized by arrows in.
Only specified when eventually no longer (coordinatewise). -/
def highBits (Y : ι → DigitBand I) (a : MDeck B X) : MDeck B Y :=
  Function.invFun Set.Ici {b | Map (fun i => up (Y i) (X i)) b a}

/-- Restriction to an eventual sub-ribbon. -/
def window (Y : ι → DigitBand I) (a : MDeck B X) : MDeck B Y :=
  lowBits Y (highBits (fun i => (X i).high (Y i).lo) a)

abbrev pane {J : ι → Region} (K : ι → Region)
    (a : Obj B (fun i => Columns I (J i))) : Obj B (fun i => Columns I (K i)) :=
  window (X := fun i _ => J i) (fun i _ => K i) a

variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
  {a : MDeck B X} {c : Obj B Z}

section

variable {L H : ι → DigitBand I} (h : ∀ᶠ i in B.U, X i = Y i)
  (p : ∀ i, (Y i).Widths (L i) (H i))
include h

private lemma map_Q {f : ∀ i, Labels (L i) → Z i} :
    Map f (gradeQ (fun i => (p i).split) (a.retag Y)) c ↔
      Map (fun i x => f i (down (X i) (L i) x)) a c := by
  rw [map_gradeQ (fun i => (p i).good)]
  change Map (fun i y => f i ((p i).good.proj y)) _ _ ↔ _
  simp only [DigitBand.Widths.proj]
  constructor
  · intro g
    refine (g.comp (map_retag h a)).congr_eventually ?_
    filter_upwards [h] with i hi
    rw [← hi, down_self]
    exact fun _ => rfl
  · intro g
    refine (g.comp (map_from_retag h a)).congr_eventually ?_
    filter_upwards [h] with i hi
    rw [← hi, down_self]
    exact fun _ => rfl

private lemma map_K {f : ∀ i, Z i → Labels (H i)} :
    Map f c (gradeK (fun i => (p i).split) (a.retag Y)) ↔
      Map (fun i z => up (H i) (X i) (f i z)) c a := by
  rw [map_gradeK (fun i => (p i).good)]
  change Map (fun i z => (p i).good.incl (f i z)) _ _ ↔ _
  simp only [DigitBand.Widths.incl]
  constructor
  · intro g
    refine ((map_from_retag h a).comp g).congr_eventually ?_
    filter_upwards [h] with i hi
    rw [← hi, down_self]
    exact fun _ => rfl
  · intro g
    refine ((map_retag h a).comp g).congr_eventually ?_
    filter_upwards [h] with i hi
    rw [← hi, down_self]
    exact fun _ => rfl

lemma lowBits_patch (a : MDeck B X) :
    lowBits L a = gradeQ (fun i => (p i).split) (a.retag Y) := by
  unfold lowBits
  have e : {b | Map (fun i => down (X i) (L i)) a b} =
      Set.Iic (gradeQ (fun i => (p i).split) (a.retag Y)) :=
    Set.ext fun _ => (map_Q h p (f := fun _ => id)).symm.trans map_id_iff
  rw [e, Function.leftInverse_invFun Set.Iic_injective]

lemma highBits_patch (a : MDeck B X) :
    highBits H a = gradeK (fun i => (p i).split) (a.retag Y) := by
  unfold highBits
  have e : {b | Map (fun i => up (H i) (X i)) b a} =
      Set.Ici (gradeK (fun i => (p i).split) (a.retag Y)) :=
    Set.ext fun _ => (map_K h p (f := fun _ => id)).symm.trans map_id_iff
  rw [e, Function.leftInverse_invFun Set.Ici_injective]

end

section
variable {L H : ι → DigitBand I}

omit [Finite I] [Arena.Facts] in
lemma exists_patch (p : ∀ᶠ i in B.U, (X i).Widths (L i) (H i)) :
    ∃ Y : ι → DigitBand I, (∀ᶠ i in B.U, X i = Y i) ∧
      ∀ i, (Y i).Widths (L i) (H i) :=
  ⟨_, p.mono (fun _ hi => (DigitBand.match_eq hi).symm),
    fun _ => DigitBand.match_widths _ _ _⟩

lemma lowBits_grade (p : ∀ i, (X i).Parts (L i) (H i)) (a : MDeck B X) :
    lowBits L a = gradeQ (fun i => (p i).split) a := by
  rw [lowBits_patch (.of_forall fun _ => rfl) (fun i => (p i).widths), retag_self]
  rfl

lemma highBits_grade (p : ∀ i, (X i).Parts (L i) (H i)) (a : MDeck B X) :
    highBits H a = gradeK (fun i => (p i).split) a := by
  rw [highBits_patch (.of_forall fun _ => rfl) (fun i => (p i).widths), retag_self]
  rfl

end

variable (h : ∀ᶠ i in B.U, (Y i).Shorter (X i))
include h

lemma map_lowBits {f : ∀ i, Labels (Y i) → Z i} :
    Map f (lowBits Y a) c ↔ Map (fun i x => f i (down (X i) (Y i) x)) a c := by
  obtain ⟨_,e,p⟩ := exists_patch (h.mono fun _ hi => hi.widths_lo)
  rw [lowBits_patch e p, map_Q e p]

lemma map_highBits {f : ∀ i, Z i → Labels (Y i)} :
    Map f c (highBits Y a) ↔ Map (fun i z => up (Y i) (X i) (f i z)) c a := by
  obtain ⟨_,e,p⟩ := exists_patch (h.mono fun _ hi => hi.widths_hi)
  rw [highBits_patch e p, map_K e p]

end Obj

namespace Raw.Shows

variable {a : MDeck B X} {x : MDeckRaw B X} {L H : ι → DigitBand I}

lemma lowBits {t : MDeckRaw B L} (hx : x.Shows a)
    (h : ∀ᶠ i in B.U, ∃ p : (X i).Widths (L i) (H i), t i = Arena.gradeQ p.split (x i)) :
    t.Shows (a.lowBits L) := by
  obtain ⟨Y,e,q⟩ := Obj.exists_patch (h.mono fun _ hi => hi.choose)
  rw [Obj.lowBits_patch e q]
  refine ((hx.retag e).gradeQ (fun i => (q i).good)).congr_eventually ?_
  filter_upwards [h,e] with i hi ei
  obtain ⟨p,hp⟩ := hi
  rw [hp]
  dsimp only [Raw.gradeQ, Raw.retag]
  -- Rebind the concatenation proof across the ribbon rewrite.
  suffices ∀ r : (Y i).Widths (L i) (H i), Arena.gradeQ r.split (DigitBand.retag (Y i) (x i)) =
      Arena.gradeQ p.split (x i) from this (q i)
  rw [← ei, DigitBand.retag_self]
  exact fun _ => rfl

lemma highBits {t : MDeckRaw B H} (hx : x.Shows a)
    (h : ∀ᶠ i in B.U, ∃ p : (X i).Widths (L i) (H i), t i = Arena.gradeK p.split (x i)) :
    t.Shows (a.highBits H) := by
  obtain ⟨Y,e,q⟩ := Obj.exists_patch (h.mono fun _ hi => hi.choose)
  rw [Obj.highBits_patch e q]
  refine ((hx.retag e).gradeK (fun i => (q i).good)).congr_eventually ?_
  filter_upwards [h,e] with i hi ei
  obtain ⟨p,hp⟩ := hi
  rw [hp]
  dsimp only [Raw.gradeK, Raw.retag]
  -- Rebind the concatenation proof across the ribbon rewrite.
  suffices ∀ r : (Y i).Widths (L i) (H i), Arena.gradeK r.split (DigitBand.retag (Y i) (x i)) =
      Arena.gradeK p.split (x i) from this (q i)
  rw [← ei, DigitBand.retag_self]
  exact fun _ => rfl

end Raw.Shows

end LimitStates

end OAI.NumberTheory.Transcendence.PeriodBounds

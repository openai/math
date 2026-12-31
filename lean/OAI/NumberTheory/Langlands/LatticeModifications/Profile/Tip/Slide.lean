module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlideArc
public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel

/-!
# Statement: adjacent exchange on chains and arcs

P4, exchange:theorem, item (1). `Tied` is the graph of the identification:
it suffices to agree at all the unchanged vertices. The depth estimate
is stated in the strong form: comparing two pairs, if the two outside
vertices agree through s, the two new middle vertices agree through
s − L, with no requirement on the old middle. No loss at any other
vertex (exact equality). Apply symmetrically for the inverse direction.

Use any complete algebraically closed ground field of characteristic p.
Arc identification stated locally, arbitrary strict affinoid domain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (t : P.Tip)
  (c : P.Panel → Tag p K) (d : t.dst.Panel → Tag p K)

/-- Unchanged tags, and tile (with measured loss L) on the crossing pair. -/
structure Slidable (L : ℝ) : Prop where
  tag : ∀ j, c j = d (t.panel j)
  cross : ∀ a (h : t.info = some a), ∃ T,
    Slit (c (.inl (t.fst h))) (c (.inl (t.snd h))) T ∧ L = -Real.log ‖T.t‖

local notation "X" => Tags.String (Tags.ofTag P π c)
local notation "Y" => Tags.String (Tags.ofTag (dst t) π d)

/-- Chain correspondence and depth transport, in one direction. -/
structure Slides (L : ℝ) : Prop where
  exchanges (x : X) : ∃! y : Y, t.Tied x y
  arcs (A : Slip K) (v : A.pt → X) (w : A.pt → Y) :
    (∀ z, t.Tied (v z) (w z)) → A.IsArc π c v → A.IsArc π d w
  depth {a} (h : t.info = some a) {s : ℝ} (hs : L < s)
      {x x' : X} {y y' : Y} : t.Tied x y → t.Tied x' y' →
    Coset.Close (Tags.depth p K s) (x.lat (t.fst h).castSucc) (x'.lat (t.fst h).castSucc) →
    Coset.Close (Tags.depth p K s) (x.lat (t.snd h).succ) (x'.lat (t.snd h).succ) →
    Coset.Close (Tags.depth p K (s - L))
      (y.lat (t.vertex (t.fst h).succ)) (y'.lat (t.vertex (t.fst h).succ))

def Correspond (L : ℝ) : Prop :=
  t.Slides π c d L ∧ t.symm.Slides π d c L

variable {t c d}

omit [CompleteSpace K] in
lemma Slidable.symm {L} (r : t.Slidable c d L) : t.symm.Slidable d c L where
  tag j := by rw [r.tag,t.symm_panel,Equiv.apply_symm_apply]
  cross a h := by
    change t.info.map _ = _ at h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨T,hT,l⟩ := r.cross b hb
    rw [r.tag, r.tag] at hT
    change Slit (d (.inl (t.leg _))) (d (.inl (t.leg _))) T at hT
    rw [t.leg_fst,t.leg_snd] at hT
    exact ⟨_,hT.symm,l⟩

lemma Slidable.standard {a} (h : t.info = some a)
    (tag : ∀ j, c j = d (t.panel j))
    (x y : unitBall K) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (n : ‖x‖ ≠ ‖y‖)
    (fst : c (.inl (t.fst h)) = Tag.standard p x hx)
    (snd : c (.inl (t.snd h)) = Tag.standard p y hy) :
    t.Slidable c d (-Real.log (max ‖x‖ ‖y‖)) where
  tag := tag
  cross b k := by
    obtain rfl := Option.some.inj (h.symm.trans k)
    rw [fst,snd]
    obtain ⟨T,hT,l⟩ := Slit.standard p x y hx hy n
    exact ⟨_,hT,by rw [l]⟩

variable {π} {L : ℝ}

lemma Correspond.arc_iff (r : t.Correspond π c d L)
    {v : A.pt → X} {w : A.pt → Y} (h : ∀ z, t.Tied (v z) (w z)) :
    A.IsArc π c v ↔ A.IsArc π d w :=
  ⟨r.1.arcs _ _ _ h,r.2.arcs _ _ _ (fun z => (h z).symm)⟩

lemma Correspond.graph (r : t.Correspond π c d L) :
    ∃ f : X ≃ Y, (∀ x, t.Tied x (f x)) ∧
      ∀ (A : Slip K) (v : A.pt → X), A.IsArc π c v ↔ A.IsArc π d (f ∘ v) := by
  choose f hf using fun x => (r.1.exchanges x).exists
  choose g hg using fun x => (r.2.exchanges x).exists
  exact ⟨⟨f,g,
    fun x => (r.2.exchanges _).unique (hg _) (hf x).symm,
    fun x => (r.1.exchanges _).unique (hf _) (tied_symm.mp (hg x))⟩,
    hf, fun _ _ => r.arc_iff (fun _ => hf _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

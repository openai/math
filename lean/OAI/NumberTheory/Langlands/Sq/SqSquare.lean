module

public import OAI.NumberTheory.Langlands.Sq.SqBasic

/-!
# Arrows on subquotients

For subquotient relations q : X ↛ Y, q' : X' ↛ Y':
* `q.Carries q' f`: f : X → X' respects the endpoints.
* `q.Square q' f g`: f induces g : Y → Y' (the pair respects the relations).
* If `h : q.Carries q' f`, there is a unique g fitting such a square: `h.map`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac

variable {C : Ac} [Abel C]
  {X Y X' Y' X'' Y'' : C}
  (q : Sq X Y) (q' : Sq X' Y')

/-- Send both interval endpoints into the corresponding endpoints. -/
structure Carries (f : Mor X X') : Prop where
  lo : f.push q.lo ≤ q'.lo
  hi : f.push q.hi ≤ q'.hi

/-- The arrows respect subquotient relation. -/
def Square (f : Mor X X') (g : Mor Y Y') : Prop :=
  ∀ ⦃x y⦄, q.has x y → q'.has (f x) (g y)

theorem square_iff (f : Mor X X') (g : Mor Y Y') :
    q.Square q' f g ↔ (bip.map f g).push q.rel ≤ q'.rel := by
  rw [Mor.push_le_iff]
  constructor
  · intro h p hp
    simpa using h ((q.mem_rel).mp hp)
  · intro h x y he
    simpa using h (show bip.pair x y ∈ q.rel from he)

theorem square_aid : q.Square q (aid X) (aid Y) := fun _ _ h => by simpa

theorem square_zero : q.Square q' 0 0 := fun _ _ _ => by simp [q'.has_zero]

theorem square_refl (f : Mor X X') : (refl X).Square (refl X') f f := by
  intro x y h
  rw [refl_has] at h ⊢
  rw [h]

variable {q q'} {q'' : Sq X'' Y''}
  {f : Mor X X'} {g : Mor Y Y'}

namespace Square

theorem seq {f' : Mor X' X''} {g' : Mor Y' Y''}
    (h : q.Square q' f g) (k : q'.Square q'' f' g') :
    q.Square q'' (f ≫ₐ f') (g ≫ₐ g') := by
  intro x y he
  simpa using k (h he)

theorem add {f' : Mor X X'} {g' : Mor Y Y'}
    (h : q.Square q' f g) (k : q.Square q' f' g') :
    q.Square q' (f + f') (g + g') := by
  intro x y he
  simpa using q'.has_add (h he) (k he)

theorem neg (h : q.Square q' f g) :
    q.Square q' (-f) (-g) := by
  intro x y he
  simpa using q'.has_neg (h he)

theorem unique {g' : Mor Y Y'} (h : q.Square q' f g) (k : q.Square q' f g') :
    g = g' := Mor.ext fun y => by
  obtain ⟨x, he⟩ := q.exists_has y
  exact q'.uniq (h he) (k he)

theorem push_le_iff (h : q.Square q' f g) {U : Sb Y} {U' : Sb Y'} :
    g.push U ≤ U' ↔ f.push (q.pull U) ≤ q'.pull U' := by
  rw [Mor.push_le_iff, Mor.push_le_iff]
  constructor
  · intro hh x hx
    obtain ⟨y, hy, he⟩ := q.mem_pull.mp hx
    exact (q'.mem_pull_iff (h he) _).mpr (hh hy)
  · intro hh y hy
    obtain ⟨x, he⟩ := q.exists_has y
    exact (q'.mem_pull_iff (h he) _).mp (hh ((q.mem_pull_iff he _).mpr hy))

theorem carries (h : q.Square q' f g) : q.Carries q' f where
  lo := h.push_le_iff.mp (by rw [Mor.push_bot])
  hi := h.push_le_iff.mp le_top

theorem pull_pull (h : q.Square q' f g) (U' : Sb Y') :
    q.pull (g.pull U') = f.pull (q'.pull U') ⊓ q.hi := by
  refine le_antisymm (le_inf ?_ (q.pull_le_hi _)) ?_
  · rw [← Mor.push_le_iff, ← h.push_le_iff, Mor.push_le_iff]
  · rintro x ⟨hx, hx'⟩
    obtain ⟨y, he⟩ := q.mem_hi.mp hx'
    exact (q.mem_pull_iff he _).mpr ((q'.mem_pull_iff (h he) _).mp hx)

theorem push (h : q.Square q' f g) (U : Sb Y) :
    g.push U = q'.push (f.push (q.pull U)) := by
  apply eq_of_forall_ge_iff
  intro U'
  have he : f.push (q.pull U) ≤ q'.hi :=
    (f.push_mono (q.pull_le_hi U)).trans h.carries.hi
  rw [h.push_le_iff, q'.push_le_iff, inf_eq_left.mpr he]

theorem pull_push (h : q.Square q' f g) (U : Sb Y) :
    q'.pull (g.push U) = f.push (q.pull U) ⊔ q'.lo := by
  rw [h.push, q'.pull_push, inf_eq_left.mpr ((f.push_mono (q.pull_le_hi U)).trans h.carries.hi)]

theorem monic_iff (h : q.Square q' f g) :
    g.Monic ↔ f.pull q'.lo ⊓ q.hi = q.lo := by
  rw [Mor.monic_iff_ker, ← Mor.pull_bot, ← q.pull_injective.eq_iff, h.pull_pull]
  rfl

theorem epic_iff (h : q.Square q' f g) :
    g.Epic ↔ f.push q.hi ⊔ q'.lo = q'.hi := by
  rw [Mor.epic_iff_range, ← Mor.push_top, ← q'.pull_injective.eq_iff, h.pull_push]
  rfl

theorem monic (h : q.Square q' f g) (hf : f.pull q'.lo = q.lo) :
    g.Monic :=
  h.monic_iff.mpr (by rw [hf, inf_eq_left.mpr q.lo_le_hi])

theorem epic (h : q.Square q' f g) (hf : f.push q.hi = q'.hi) :
    g.Epic :=
  h.epic_iff.mpr (by rw [hf, sup_eq_left.mpr q'.lo_le_hi])

theorem push_pull_iso {e : IsoA X X'} {e' : IsoA Y Y'}
    (h : q.Square q' e.hom e'.hom) (k : q'.Square q e.inv e'.inv)
    (U : Sb Y) :
    e.hom.push (q.pull U) = q'.pull (e'.hom.push U) := by
  apply le_antisymm (h.push_le_iff.mp le_rfl)
  rw [e.push_eq_pull, ← Mor.push_le_iff, ← k.push_le_iff, ← Mor.seq_push, e'.hom_inv,
    Mor.aid_push]

end Square

namespace Carries

theorem exists_square (h : q.Carries q' f) : ∃ g, q.Square q' f g := by
  let S := (q.prod (refl Y')).push ((bip.map f (aid Y')).pull q'.rel)
  have hs {x y} (he : q.has x y) (y') :
      bip.pair y y' ∈ S ↔ q'.has (f x) y' := by
    simp [S, mem_push]
    constructor
    · rintro ⟨p, hp, h1, rfl⟩
      have hx : x - bip.fst.act p ∈ q.lo := q.mem_lo.mpr (by simpa using q.has_sub he h1)
      have hx' := h.lo (show f (x - bip.fst.act p) ∈ f.push q.lo from ⟨_, hx, rfl⟩)
      simpa using q'.has_add (q'.mem_lo.mp hx') hp
    · intro hy
      exact ⟨bip.pair x y', by simp [hy, he]⟩
  have hg : S.IsGraph := by
    intro y
    obtain ⟨x, hx⟩ := q.exists_has y
    have hx' : f x ∈ q'.hi := h.hi ⟨x, q.in_hi hx, rfl⟩
    obtain ⟨y', hy⟩ := q'.mem_hi.mp hx'
    exact ⟨y', (hs hx _).mpr hy, fun _ hz => q'.uniq ((hs hx _).mp hz) hy⟩
  obtain ⟨g, hg⟩ := hg.exists_graph
  exact ⟨g, fun x y hx => (hs hx _).mp (by rw [← hg]; simp)⟩

/-- Induced arrow. -/
def map (h : q.Carries q' f) : Mor Y Y' :=
  h.exists_square.choose

theorem square (h : q.Carries q' f) : q.Square q' f h.map :=
  h.exists_square.choose_spec

theorem seq {f' : Mor X' X''} (h : q.Carries q' f) (k : q'.Carries q'' f') :
    q.Carries q'' (f ≫ₐ f') :=
  (h.square.seq k.square).carries

theorem map_seq {f' : Mor X' X''} (h : q.Carries q' f) (k : q'.Carries q'' f') :
    (h.seq k).map = h.map ≫ₐ k.map :=
  (h.seq k).square.unique (h.square.seq k.square)

end Carries

variable (q q')

def iso (e : IsoA X X') (hlo : e.hom.push q.lo = q'.lo) (hhi : e.hom.push q.hi = q'.hi) :
    IsoA Y Y' :=
  let h : q.Carries q' e.hom := ⟨hlo.le, hhi.le⟩
  ((h.square.monic (by rw [← hlo, e.hom_monic.pull_push])).isIso (h.square.epic hhi)).iso

theorem square_iso (e : IsoA X X') (hlo hhi) :
    q.Square q' e.hom (q.iso q' e hlo hhi).hom :=
  (show q.Carries q' e.hom from ⟨hlo.le, hhi.le⟩).square

theorem square_snd : (q.prod q').Square q' bip.snd bip.snd :=
  fun _ _ h => ((q.prod_has _).mp h).2

theorem square_fst : (q.prod q').Square q bip.fst bip.fst :=
  fun _ _ h => ((q.prod_has _).mp h).1

theorem square_inl : q.Square (q.prod q') bip.inl bip.inl :=
  fun _ _ h => by simp [h, q'.has_zero]

theorem square_inr : q'.Square (q.prod q') bip.inr bip.inr :=
  fun _ _ h => by simp [h, q.has_zero]

variable {q q'} {Z Z' : C} {r : Sq Y Z} {r' : Sq Y' Z'} {i : Mor Z Z'}

theorem Square.horiz (h : q.Square q' f g) (k : r.Square r' g i) :
    (q.seq r).Square (q'.seq r') f i := by
  intro x z he
  obtain ⟨y, h1, h2⟩ := (q.seq_has r).mp he
  exact (q'.seq_has r').mpr ⟨g y, h h1, k h2⟩

theorem Square.cancel (h : q.Square q' f g) (k : (q.seq r).Square (q'.seq r') f i) :
    r.Square r' g i := by
  intro y z he
  obtain ⟨x, hx⟩ := q.exists_has y
  obtain ⟨y', h1, h2⟩ := (q'.seq_has _).mp (k ((q.seq_has _).mpr ⟨_, hx, he⟩))
  rwa [q'.uniq (h hx) h1]

theorem square_epi (f : Mor X X') (hf : f.Epic) :
    (refl X).Square (epi f hf) (aid X) f := by
  intro x y he
  simpa using congrArg f (refl_has.mp he)

theorem square_mono (f : Mor X X') (hf : f.Monic) :
    (mono f hf).Square (refl X') (aid X') f := by
  intro x y he
  simpa using ((mono_has hf).mp he).symm

end OAI.NumberTheory.Langlands.Sq

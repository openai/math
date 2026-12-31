module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spools
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss

/-!
# Hard unary PM
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}

open Tide Haul Sack

variable {p : Lamps M} {x : Qty} {c : ℝ} {a b : Sack M}

lemma spray_early {w Y} (hne : s.F.Nonempty) (g : Spray s w Y) : Early s Y :=
  g.early.mono fun _ hi m _ e gate => hi m e (gate hne)

lemma spray_freight {w Y E} (g : Spray s w Y) (e : RankOne M s.U E) :
    Freight s (fun _ => w) (.word Y E) where
  allowed := by simpa using g.allowed
  spare := by simpa using g.spare
  term := by
    filter_upwards [g.width] with i hi j
    dsimp only
    rw [Batch.word_term]
    exact ⟨rfl, hi⟩
  bound := ⟨1, e.mono fun i hi => by rw [weight_word, hi]⟩

/-- As in `Arc.floats`, including a rank-one battery. -/
lemma hardy_of_arc {f : Tape M a.box b.box} {F} (h : Arc s F a b f)
    (hp : Aboard s p) (hne : s.F.Nonempty)
    (hx : s.F.White x) (ha : Near s a.year x) (hb : Near s b.year x) :
    Hardy s p f := by
  obtain ⟨W,k,g⟩ := h.early
  refine ⟨W,k,?_⟩
  intro w Y y d E e
  have m := Approaches.const (U := s.U) y.supports
  apply h.carries hp (spray_freight y e)
    (by simpa using g (spray_early hne y) d)
    _ (ha.plus_approach m) (hb.plus_approach m)
  refine ⟨hx.supports.add y.supports, add_nonneg hx.nonneg y.nonneg, fun r q => ?_⟩
  obtain ⟨z,v⟩ := hx.positive r q
  exact ⟨z, add_pos_of_pos_of_nonneg v (y.nonneg _)⟩

lemma spools_of_pull (hp : Aboard s p) (hne : s.F.Nonempty) (hx : s.F.White x)
    {Y r P} (t : Pull s x c Y r P a b) : Spools s p x r a.box b.box := by
  induction t with
  | step F f ha _ hb _ u _ h _ =>
    have l := ha.sailed hp.pad
    have m := hb.sailed hp.pad
    exact .edge f (l.swarm hx) (m.swarm hx)
      ((h.floats hp hx l.near m.near).neutral (fun i => (hp.full i).toGood))
      (hardy_of_arc h hp hne hx l.near m.near) u
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

variable {X X' : Batch M.N} {u u' : I → Qty} {m m' : I → Marker}

lemma valid_uniform (e : Swell M s x X u m c) :
    (uniform X u m).Valid s x c where
  approaches := e.marked.approaches
  allowed := e.marked.allowed
  spare := e.marked.regular.spare
  term := by
    filter_upwards [e.marked.term, e.marked.badge] with i t b j
    exact ⟨(t j).1, (t j).2, b.1 j, b.2.1.1, b.2.2⟩
  converges := e.mass.congr' uniform_mono.mass.symm


lemma high_of_swell (e : Swell M s x X u m c) : High s m :=
  e.marked.badge.mono fun _ b => b.2.1.2.1

lemma fit_empty (s : Station I) (a : Sack M) : a.Fit s (fun _ => ∅) :=
  Eventually.of_forall fun i => ⟨by simp, fun _ => (s.K i).empty_before _⟩

lemma fitsMono_uniform (e : Swell M s x X u m c)
    (ne : ∀ᶠ i in s.U.f, Nonempty (X i).idx) :
    (uniform X u m).FitsMono s (fun _ => ∅) m := by
  have k : ∀ᶠ i in s.U.f, (m i).word ⊆ X.use i := by
    filter_upwards [e.marked.badge, ne] with i b h
    obtain ⟨j⟩ := h
    exact (b.1 j).subset.trans (X.subset_use i j)
  exact ⟨fit_empty .., uniform_mono,
    e.marked.badge.mono fun i b => ⟨b.2.1.1, b.2.2, (s.K i).empty_before _⟩,
    e.marked.allowed.mono k, e.marked.regular.spare.mono k⟩

lemma fitsMono_of_empty (h : a.FitsMono s (fun _ => ∅) m)
    (z : ∀ᶠ i in s.U.f, IsEmpty (b.box i).idx) :
    b.FitsMono s (fun _ => ∅) m :=
  ⟨fit_empty .., z.mono fun _ hz j => (hz.false j).elim, h.ok, h.allowed, h.spare⟩


lemma neutral_empty (hp : Aboard s p) (f : Tape M X X')
    (z : ∀ᶠ i in s.U.f, IsEmpty (X i).idx) (z' : ∀ᶠ i in s.U.f, IsEmpty (X' i).idx) :
    f.Neutral s p := by
  rw [Tape.neutral_damage]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [z, z'] with i h h'
  symm
  apply (hp.full i).toGood.damage_iso
  refine ⟨0, ?_, ?_⟩
  · rw [← M.fire_id i (X i)]
    exact (M.fire_ext i _ (fun j => (h.false j).elim)).symm
  · rw [← M.fire_id i (X' i)]
    exact (M.fire_ext i _ (fun j => (h'.false j).elim)).symm

lemma spools_empty (hp : Aboard s p) (l : Swarm s x X) (r : Swarm s x X')
    (z : ∀ᶠ i in s.U.f, IsEmpty (X i).idx) (z' : ∀ᶠ i in s.U.f, IsEmpty (X' i).idx)
    (t) : Spools s p x t X X' :=
  .edge (fun _ => 0) l r (neutral_empty hp _ z z')
    ⟨_, l.spare, fun _ _ _ _ => neutral_empty hp _
      (z.mono fun _ h => ⟨fun j => h.false j.1⟩)
      (z'.mono fun _ h => ⟨fun j => h.false j.1⟩)⟩
    (z.mono fun _ h j => (h.false j).elim)


theorem spindle_of_law (hp : Aboard s p) (hne : s.F.Nonempty)
    (law : Law s M) (x : Qty) :
    Spindle s p x := by
  intro X X' u u' m m' c e e' t ht
  have z : s.Open (fun _ => ∅) :=
    ⟨e.marked.regular.spare.mono (.of_forall fun _ => Finset.empty_subset _),
      .of_forall fun _ t ht => by simp at ht⟩
  have h := law _ .empty z _ ht _ _ (valid_uniform e) (valid_uniform e')
  have step (m n) (l r) (g : High s m) (g' : High s n) : Spools s p x t X X' :=
    spools_of_pull hp hne e.white ((h m n l r).2 g (.inl g'))
  have a := high_of_swell e
  have b := high_of_swell e'
  have d (X : Batch M.N) :
      (∀ᶠ i in s.U.f, Nonempty (X i).idx) ∨ (∀ᶠ i in s.U.f, IsEmpty (X i).idx) :=
    Ultrafilter.eventually_or.mp (.of_forall fun i => (isEmpty_or_nonempty _).symm)
  rcases d X with l | l <;> rcases d X' with r | r
  · exact step _ _ (fitsMono_uniform e l) (fitsMono_uniform e' r) a b
  · have v := fitsMono_uniform e l
    exact step _ _ v (fitsMono_of_empty v r) a a
  · have v := fitsMono_uniform e' r
    exact step _ _ (fitsMono_of_empty v l) v b b
  · exact spools_empty hp (((valid_uniform e).sailed hp.pad).swarm e.white)
      (((valid_uniform e').sailed hp.pad).swarm e.white) l r t

theorem spindle [Haul.Ready] (hp : Aboard s p) (hne : s.F.Nonempty)
    (x : Qty) : Spindle s p x :=
  spindle_of_law hp hne (Haul.Ready.law hp) x

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge

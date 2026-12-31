module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Networks of split placements

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

variable {i : I} {p q : Pkt (M.N i) Grade}

section peg

variable {x y : Atom (M.N i) Grade}

/-- Identity wire between identical cells. -/
def peg (M : Machine I) (i : I) {x y : Atom (M.N i) Grade} (h : x = y) :
    Ent (M.R i) (M.bench i).A x y :=
  h ▸ Ent.id _ _ _

lemma peg_seq (h : x = y) : (peg M i h).seq (peg M i h.symm) = Ent.id _ _ _ := by
  subst y
  exact Ent.id_seq _

def Plain {M : Machine I} {i : I} {x y : Atom (M.N i) Grade}
    (f : Ent (M.R i) (M.bench i).A x y) : Prop :=
  f = 0 ∨ ∃ h, f = peg M i h

lemma Plain.zero_of_ne {f : Ent (M.R i) (M.bench i).A x y}
    (h : Plain f) (hne : x.g ≠ y.g) : f = 0 := by
  rcases h with h|⟨rfl,_⟩
  · exact h
  · contradiction

lemma Plain.accepts {G : Guard M} {f : Ent (M.R i) (M.bench i).A x y}
    (h : Plain f) (g : G.Coherent i) : G.accepts i f := by
  rcases h with rfl|⟨rfl,rfl⟩
  · exact g.zero ..
  · exact (g.id _).ofEq rfl
end peg

structure Place (M : Machine I) (i : I) (p q : Pkt (M.N i) Grade) where
  f : p.idx → q.idx
  inj : Function.Injective f
  fit (x) : p.term x = q.term (f x)

namespace Place

variable (u : Place M i p q)

def push : Mat (M.R i) (M.bench i).A p q :=
  Mat.rows u.f (fun x => peg M i (u.fit x))

def pull : Mat (M.R i) (M.bench i).A q p :=
  Mat.cols u.f (fun x => peg M i (u.fit x).symm)

lemma plain_push (x y) : Plain (u.push.at x y) := by
  unfold push
  by_cases h : u.f x = y
  · subst y; rw [Mat.rows_same]; exact .inr ⟨_,rfl⟩
  · exact .inl (Mat.rows_ne _ _ h)

lemma plain_pull (y x) : Plain (u.pull.at y x) := by
  unfold pull
  by_cases h : u.f x = y
  · subst y; rw [Mat.cols_same]; exact .inr ⟨_,rfl⟩
  · exact .inl (Mat.cols_ne _ _ h)

lemma push_pull : u.push.seq u.pull = Mat.id _ _ _ := by
  unfold push pull
  apply Mat.eq_id
  · intro x
    rw [Mat.rows_seq_at, Mat.cols_same, peg_seq]
  · intro x y h
    rw [Mat.rows_seq_at, Mat.cols_ne _ _ (u.inj.ne h.symm), Ent.seq_zero]

lemma proj_in {y} (hy : y ∈ Set.range u.f) (z) :
    (u.pull.seq u.push).at y z = (Mat.id _ _ _).at y z := by
  rcases hy with ⟨x,rfl⟩
  unfold pull push
  rw [Mat.seq_at, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Mat.cols_same]
    by_cases h : u.f x = z
    · subst z; rw [Mat.rows_same, Mat.id_same]; exact peg_seq _
    · rw [Mat.rows_ne _ _ h, Mat.id_ne _ _ _ h, Ent.seq_zero]
  · intro a _ ne
    rw [Mat.cols_ne _ _ (u.inj.ne ne), Ent.zero_seq]

lemma proj_out {y} (hy : y ∉ Set.range u.f) (z) :
    (u.pull.seq u.push).at y z = 0 := by
  rw [Mat.seq_at]
  apply Finset.sum_eq_zero
  intro a _
  have ne : u.f a ≠ y := fun e => hy ⟨_,e⟩
  rw [pull, Mat.cols_ne _ _ ne, Ent.zero_seq]

/-- Packet on complement indices. -/
def Rest := {y // y ∉ Set.range u.f}

instance : Fintype u.Rest := by unfold Rest; exact Fintype.ofFinite _

def rest : Pkt (M.N i) Grade :=
  ⟨.fin (Fintype.card u.Rest), fun z => q.term ((Fintype.equivFin u.Rest).symm z).1⟩

def other : Place M i u.rest q where
  f z := ((Fintype.equivFin u.Rest).symm z).1
  inj := Subtype.val_injective.comp (Fintype.equivFin u.Rest).symm.injective
  fit _ := rfl

lemma range_other (y) : y ∈ Set.range u.other.f ↔ y ∉ Set.range u.f := by
  constructor
  · rintro ⟨z,rfl⟩; exact ((Fintype.equivFin u.Rest).symm z).2
  · intro h
    obtain ⟨z,hz⟩ := (Fintype.equivFin u.Rest).symm.surjective ⟨y,h⟩
    exact ⟨z, congrArg (fun a : u.Rest => a.1) hz⟩

lemma sum_proj :
    u.pull.seq u.push + u.other.pull.seq u.other.push = Mat.id _ _ _ := by
  refine Mat.ext fun y z => ?_
  rw [Mat.add_at]
  by_cases h : y ∈ Set.range u.f
  · rw [u.proj_in h, u.other.proj_out (fun a => (u.range_other _).mp a h), add_zero]
  · rw [u.proj_out h, u.other.proj_in ((u.range_other _).mpr h), zero_add]

lemma sum_rest (w : Atom (M.N i) Grade → ℝ) :
    (∑ x, w (p.term x)) + (∑ z, w (u.rest.term z)) = ∑ y, w (q.term y) := by
  let f := Sum.elim u.f u.other.f
  have bij : Function.Bijective f := by
    have ne (x z) : u.f x ≠ u.other.f z := fun e =>
      (u.range_other _).mp ⟨z,rfl⟩ ⟨x,e⟩
    constructor
    · rintro (x|z) (x'|z') h
      · exact congrArg _ (u.inj h)
      · exact (ne x z' h).elim
      · exact (ne x' z h.symm).elim
      · exact congrArg _ (u.other.inj h)
    · intro y
      by_cases hy : y ∈ Set.range u.f
      · obtain ⟨x,rfl⟩ := hy
        exact ⟨.inl x,rfl⟩
      · obtain ⟨z,rfl⟩ := (u.range_other y).mpr hy
        exact ⟨.inr z,rfl⟩
  rw [← (Equiv.ofBijective f bij).sum_comp (fun y => w (q.term y)), Fintype.sum_sum_type]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => congrArg w (u.fit x))

end Place

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

variable {p q : Sheet M.N D}

/-- Grade cells in the source occur among those of the target (ignoring multiplicity). -/
def Trace (e : Edict M D ι) (p q : Sheet M.N D) : Prop :=
  ∀ᶠ i in e.st.U.f, ∀ x, ∃ y, ((p.box i).term x).g = ((q.box i).term y).g

/-- Whiskerable criterion of iso in the tester. -/
structure Trim (e : Edict M D ι) (p q : Sheet M.N D) (f : MX M p.box q.box) : Prop where
  trace : Trace e p q
  go : e.program.Go false p q f
  inverse : ∃ g, e.program.Go false q p g ∧
    (f.seq g).Same e.st.U (.id _ _) ∧ (
    (g.seq f).Same e.st.U (.id _ _) ∨
    ∃ r a b, e.program.ok r ∧ Trace e r q ∧ rank M e.st.U r.box = 0 ∧
      e.program.Go false q r a ∧ e.program.Go false r q b ∧
      (g.seq f + a.seq b).Same e.st.U (.id _ _))

structure Net (e : Edict M D ι) (p q : Sheet M.N D) where
  tag : p.tag = q.tag
  years : I → Prop
  large : ∀ᶠ i in e.st.U.f, years i
  val (i) : years i → Place M i (p.box i) (q.box i)

namespace Net

variable (u : Net e p q)

open Classical in
def push : MX M p.box q.box := fun i _ =>
  if h : u.years i then (u.val i h).push else 0

open Classical in
def pull : MX M q.box p.box := fun i _ =>
  if h : u.years i then (u.val i h).pull else 0

omit [AddCommGroup D] in
lemma push_val {i} (hi : u.years i) (j) :
    u.push.val i j = (u.val i hi).push :=
  dite_eq_left hi

omit [AddCommGroup D] in
lemma pull_val {i} (hi : u.years i) (j) :
    u.pull.val i j = (u.val i hi).pull :=
  dite_eq_left hi

private lemma plain_go (a : e.Basic) {f : MX M p.box q.box} (ht : p.tag = q.tag)
    (h : ∀ᶠ i in e.st.U.f, ∀ j x y, Plain ((f.val i j).at x y)) :
    e.program.Go false p q f := by
  refine .invited ⟨.static ht ?_, ?_, ?_⟩
  · filter_upwards [h] with i hi
    exact fun j x y => (hi j x y).zero_of_ne
  · filter_upwards [h] with i hi
    exact fun j x y => (hi j x y).accepts (Guard.coherent_ofRegion e.region)
  · filter_upwards [h, a.guard] with i hi g
    exact fun j x y => (hi j x y).accepts g.1

lemma push_go (a : e.Basic) : e.program.Go false p q u.push := by
  apply plain_go a u.tag
  filter_upwards [u.large] with i hi
  intro j x y
  rw [u.push_val hi]
  exact Place.plain_push ..

lemma pull_go (a : e.Basic) : e.program.Go false q p u.pull := by
  apply plain_go a u.tag.symm
  filter_upwards [u.large] with i hi
  intro j x y
  rw [u.pull_val hi]
  exact Place.plain_pull ..

section
omit [AddCommGroup D]

lemma push_pull : (u.push.seq u.pull).Same e.st.U (.id _ _) := by
  filter_upwards [u.large] with i hi
  intro j
  change (u.push.val i j).seq (u.pull.val i j) = Mat.id _ _ _
  rw [u.push_val hi, u.pull_val hi, Place.push_pull]

lemma pull_push (onto : ∀ i hi, Function.Surjective (u.val i hi).f) :
    (u.pull.seq u.push).Same e.st.U (.id _ _) := by
  filter_upwards [u.large] with i hi
  intro j
  change (u.pull.val i j).seq (u.push.val i j) = Mat.id _ _ _
  rw [u.push_val hi, u.pull_val hi]
  exact Mat.ext fun y z => (u.val i hi).proj_in (onto i hi y) z

include u

lemma sub : ∀ᶠ i in e.st.U.f, ∀ x, ∃ y, (p.box i).term x = (q.box i).term y := by
  filter_upwards [u.large] with i hi
  exact fun x => ⟨_, (u.val i hi).fit x⟩

lemma trace : Trace e p q := by
  filter_upwards [u.sub] with i hi
  intro x
  obtain ⟨y,hy⟩ := hi x
  exact ⟨y, congrArg _ hy⟩

/-- Complement packet, splitting both identity and weight. -/
lemma complementary :
    ∃ r, ∃ v : Net e r q,
      (u.pull.seq u.push + v.pull.seq v.push).Same e.st.U (.id _ _) ∧
      (∀ᶠ i in e.st.U.f,
        weight M p.box i + weight M r.box i = weight M q.box i) := by
  have year (i) : ∃ r, ∃ v : u.years i → Place M i r (q.box i), ∀ hi,
      (u.val i hi).pull.seq (u.val i hi).push + (v hi).pull.seq (v hi).push =
        Mat.id _ _ _ ∧
      weight M p.box i + (∑ z, (M.bench i).rank (r.term z).aux) = weight M q.box i := by
    by_cases hi : u.years i
    · exact ⟨_, fun _ => (u.val i hi).other, fun _ =>
        ⟨Place.sum_proj _, Place.sum_rest _ (fun z => (M.bench i).rank z.aux)⟩⟩
    · exact ⟨p.box i, u.val i, fun h => False.elim (hi h)⟩
  choose box w hw using year
  let r : Sheet M.N D := ⟨box, q.tag⟩
  let v : Net e r q := ⟨rfl, u.years, u.large, w⟩
  refine ⟨r, v, ?_, u.large.mono fun i hi => (hw i hi).2⟩
  filter_upwards [u.large] with i hi
  intro j
  change (u.pull.val i j).seq (u.push.val i j) + (v.pull.val i j).seq (v.push.val i j) = _
  rw [u.pull_val hi, u.push_val hi, v.pull_val hi, v.push_val hi]
  exact (hw i hi).1

end

lemma trim (a : e.Basic) (hq : e.program.ok q) {c : ℝ}
    (hp : Tendsto (weight M p.box) e.st.U.f (𝓝 c))
    (hq' : Tendsto (weight M q.box) e.st.U.f (𝓝 c)) :
    Trim e p q u.push := by
  obtain ⟨r,v,hv,hr⟩ := u.complementary
  have zero : Tendsto (weight M r.box) e.st.U.f (𝓝 0) := by
    have h := hq'.sub hp
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [hr] with i hi
    rw [← hi, add_sub_cancel_left]
  exact ⟨u.trace, u.push_go a, u.pull, u.pull_go a, u.push_pull, .inr
    ⟨r, v.pull, v.push, ok_sub hq v.tag v.sub zero,
      v.trace, zero.limUnder_eq, v.pull_go a, v.push_go a, hv⟩⟩

end Net

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

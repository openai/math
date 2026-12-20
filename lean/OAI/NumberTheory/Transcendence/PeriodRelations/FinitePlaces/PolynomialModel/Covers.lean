module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Cuts
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.OrderedRoots

/-!
# Solving covering requests

We build a directed diagram with every elementary covering request answered.
Given such a diagram with some activity, extend it to another where all old
requests are solved, maintaining support of activity. Key: each finite set of
requests can be solved, so by compactness choose branches for all requests,
finitely compatible. Iterate countably.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory

variable {R : Type} [CommRing R] {p : ℕ}

structure Activity (D : PolynomialModel R p) where
  active {X : PolynomialModel R p} : (X ⟶ D) → Prop
  start : active (𝟙 D)
  null {X : PolynomialModel R p} (h : Null X) (x : X ⟶ D) : ¬ active x
  trim {X Y : PolynomialModel R p} {f : Y ⟶ X} (h : Trim f) (x : X ⟶ D) :
    active x → active (f ≫ x)
  nis {X Y : PolynomialModel R p} {f : Y ⟶ X} (h : Nis f) (x : X ⟶ D) :
    active x → active (f ≫ x)
  cut {X : PolynomialModel R p} {a b} (s : Cut X a b) (x : X ⟶ D) :
    active x → active (s.l ≫ x) ∨ active (s.r ≫ x)
  split {X : PolynomialModel R p} {q n} (s : Splitter X q n) (x : X ⟶ D) :
    active x → active (s.f ≫ x)

namespace Activity

variable {D X Y : PolynomialModel R p}
variable (A : Activity D)

/-- A binary branching problem. -/
structure Task (X : PolynomialModel R p) where
  S : Bool → PolynomialModel R p
  f (b : Bool) : S b ⟶ X
  gs (b : Bool) : GS p (f b).rh
  extend {Y : PolynomialModel R p} {y : Y ⟶ D} (hy : A.active y) (g : Y ⟶ X) :
    ∃ (Z : PolynomialModel R p) (i : Z ⟶ Y), A.active (i ≫ y) ∧
      ∃ (b : Bool) (k : Z ⟶ S b), k ≫ f b = i ≫ g

def trimTask {f : Y ⟶ X} (h : Trim f) : A.Task X where
  S _ := Y
  f _ := f
  gs _ := h.ge.1
  extend hy g := by
    obtain ⟨Z, k, i, s⟩ := exists_PB h.ge.1 g
    exact ⟨Z, i, A.trim (h.pull s) _ hy, true, k, s.w⟩

def nisTask {f : Y ⟶ X} (h : Nis f) : A.Task X where
  S _ := Y
  f _ := f
  gs _ := h.ge.1
  extend hy g := by
    obtain ⟨Z, k, i, s⟩ := exists_PB h.ge.1 g
    exact ⟨Z, i, A.nis (h.pull s) _ hy, true, k, s.w⟩

def cutTask {x y} (s : Cut X x y) : A.Task X where
  S := fun | true => s.L | false => s.F
  f := fun | true => s.l | false => s.r
  gs := fun | true => s.lge.1 | false => s.rge.1
  extend hy g := by
    obtain ⟨t⟩ := exists_cut (s.gc.map g.rh)
    obtain ⟨k, -, pl, pr, -⟩ := s.pbHom g t
    rcases A.cut t _ hy with hl|hr
    · exact ⟨_, _, hl, true, k.left, pl.w⟩
    · exact ⟨_, _, hr, false, k.right, pr.w⟩

def splitTask {q n} (s : Splitter X q n) : A.Task X where
  S _ := s.E
  f _ := s.f
  gs _ := s.ge.1
  extend hy g := by
    obtain ⟨t⟩ := exists_splitter (s.deg.map g.rh) (s.sep.map g.rh)
    obtain ⟨k, pb, -⟩ := s.pb g t
    exact ⟨_, _, A.split t _ hy, true, k, pb.w⟩

/-- The task solved on an arrow. -/
def solved (q : A.Task X) (f : Y ⟶ X) : Prop :=
  ∃ (b : Bool) (k : Y ⟶ q.S b), k ≫ q.f b = f

private def test (t : A.Task X) (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
    (f : X.A →ₐ[R] MvPolynomial (Fin n) R ⧸ I) : Prop :=
  ∃ (b : Bool) (k : (t.S b).A →ₐ[R] MvPolynomial (Fin n) R ⧸ I), k.comp (t.f b).algh = f

lemma small_tasks (X : PolynomialModel R p) :
    ∃ (T : Type) (t : T → A.Task X), ∀ s : A.Task X, ∃ i, ∀ (Y : PolynomialModel R p) (f : Y ⟶ X),
      A.solved (t i) f → A.solved s f := by
  let T := Set.range (A.test (X := X))
  choose t ht using show ∀ i : T, ∃ t, A.test t = i.1 from fun i ↦ i.2
  refine ⟨T, t, fun s ↦ ?_⟩
  let i : T := ⟨A.test s, s, rfl⟩
  refine ⟨i, ?_⟩
  rintro Y _ ⟨b, k, rfl⟩
  obtain ⟨n, g, hg, -⟩ := Algebra.FinitePresentation.out (R := R) (A := Y.A)
  let e := Ideal.quotientKerAlgEquivOfSurjective hg
  obtain ⟨b', h, hh⟩ : A.test s n (RingHom.ker g)
      (e.symm.toAlgHom.comp (k ≫ (t i).f b).algh) := by
    rw [← show A.test (t i) = A.test s from ht i]
    exact ⟨b, e.symm.toAlgHom.comp k.algh, rfl⟩
  refine ⟨b', hom (e.toAlgHom.comp h), hom_ext ?_⟩
  rw [comp_algh, hom_algh, AlgHom.comp_assoc, hh]
  exact AlgHom.ext fun _ ↦ e.apply_symm_apply _

def Support (x : X ⟶ D) : Prop :=
  ∃ (Y : PolynomialModel R p) (f : Y ⟶ X), A.active (f ≫ x)

lemma not_null {x : X ⟶ D} (h : A.Support x) : ¬ Null X := by
  obtain ⟨Y, f, hf⟩ := h
  exact fun n ↦ A.null (n.pull f) _ hf

structure Stage where
  I : Type
  [pre : Preorder I]
  [dir : IsDirectedOrder I]
  [ne : Nonempty I]
  obj : I → PolynomialModel R p
  map {i j} : i ≤ j → (obj j ⟶ obj i)
  root (i) : obj i ⟶ D
  supported (i) : A.Support (root i)
  id (i) : map (le_refl i) = 𝟙 _
  comp {i j k} (h : i ≤ j) (e : j ≤ k) : map e ≫ map h = map (h.trans e)
  w {i j} (h : i ≤ j) : map h ≫ root i = root j

attribute [instance] Stage.pre Stage.dir Stage.ne

lemma start_stage : Nonempty A.Stage :=
  ⟨{ I := Unit
     obj := fun _ ↦ D
     map := fun _ ↦ 𝟙 D
     root := fun _ ↦ 𝟙 D
     supported := fun _ ↦ ⟨D, 𝟙 D, by rw [Category.id_comp]; exact A.start⟩
     id := fun _ ↦ rfl
     comp := fun _ _ ↦ Category.id_comp _
     w := fun _ ↦ Category.id_comp _ }⟩

variable {A}

structure Step (S T : A.Stage) where
  π : T.I → S.I
  mono : Monotone π
  surj : Function.Surjective π
  prev (j) : T.obj j ⟶ S.obj (π j)
  sq {j k} (h : j ≤ k) : T.map h ≫ prev j = prev k ≫ S.map (mono h)
  w (j) : prev j ≫ S.root (π j) = T.root j
  solve {i} (t : A.Task (S.obj i)) :
    ∃ (j : T.I) (h : i ≤ π j), A.solved t (prev j ≫ S.map h)

namespace Build

/-- Small request family on a stage. -/
structure List (S : A.Stage) where
  L : Type
  src : L → S.I
  task (l : L) : A.Task (S.obj (src l))
  rich {i} (t : A.Task (S.obj i)) :
    ∃ (l : L) (h : i ≤ src l), ∀ (X : PolynomialModel R p) (f : X ⟶ _),
      A.solved (task l) f → A.solved t (f ≫ S.map h)

lemma start (S : A.Stage) : Nonempty (List S) := by
  choose T k hk using fun i ↦ A.small_tasks (S.obj i)
  refine ⟨⟨Σ i, T i, Sigma.fst, fun l ↦ k l.1 l.2, ?_⟩⟩
  intro i t
  obtain ⟨u, hu⟩ := hk i t
  refine ⟨⟨i, u⟩, le_rfl, fun X f hf ↦ ?_⟩
  change A.solved t (f ≫ S.map (le_refl i))
  rw [S.id, Category.comp_id]
  exact hu _ _ hf

variable {S : A.Stage} (L : List S)

structure Job where
  i : S.I
  req : Finset L.L
  ready {l} : l ∈ req → L.src l ≤ i

variable {L}

instance : Preorder (Job L) where
  le x y := x.i ≤ y.i ∧ x.req ⊆ y.req
  le_refl _ := ⟨le_rfl, subset_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

lemma ready_empty (i : S.I) : ∃ j : Job L, j.i = i := ⟨⟨i, ∅, by simp⟩, rfl⟩

instance : Nonempty (Job L) :=
  (ready_empty (L := L) (Classical.ofNonempty)).nonempty

instance : IsDirectedOrder (Job L) where
  directed x y := by
    classical
    obtain ⟨k, hx, hy⟩ := exists_ge_ge x.i y.i
    refine ⟨⟨k, x.req ∪ y.req, ?_⟩, ⟨hx, Finset.subset_union_left⟩, ⟨hy, Finset.subset_union_right⟩⟩
    intro l hl
    rcases Finset.mem_union.mp hl with h|h
    · exact (x.ready h).trans hx
    · exact (y.ready h).trans hy

def Valid (j : Job L) (b : L.L → Bool) : Prop :=
  ∃ (X : PolynomialModel R p) (f : X ⟶ S.obj j.i), A.active (f ≫ S.root j.i) ∧
    ∀ (l) (h : l ∈ j.req),
      ∃ k, k ≫ (L.task l).f (b l) = f ≫ S.map (j.ready h)

lemma Valid.desc {j j' : Job L} (le : j ≤ j') {b b' : L.L → Bool} (v : Valid j' b')
    (e : ∀ l ∈ j.req, b l = b' l) : Valid j b := by
  obtain ⟨X, f, hf, lifts⟩ := v
  refine ⟨X, f ≫ S.map le.1, by rwa [Category.assoc, S.w], ?_⟩
  intro l h
  rw [Category.assoc, S.comp, e l h]
  exact lifts l (le.2 h)

lemma valid_one (j : Job L) : ∃ b, Valid j b := by
  classical
  obtain ⟨i, s, h⟩ := j
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X, f, hf⟩ := S.supported i
    exact ⟨fun _ ↦ false, X, f, hf, by simp⟩
  | @insert r s hrs ih =>
    obtain ⟨b, X, f, hf, lifts⟩ := ih (fun h' ↦ h (Finset.mem_insert_of_mem h'))
    obtain ⟨Y, g, hg, c, k, e⟩ := (L.task r).extend hf
      (f ≫ S.map (h (Finset.mem_insert_self ..)))
    refine ⟨Function.update b r c, Y, g ≫ f, by rwa [Category.assoc], ?_⟩
    intro l hl
    rw [Category.assoc]
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rw [Function.update_self]; exact ⟨k, e⟩
    · rw [Function.update_of_ne (show l ≠ r by rintro rfl; contradiction)]
      obtain ⟨k', e'⟩ := lifts l hl
      exact ⟨g ≫ k', by rw [Category.assoc, e']⟩

open Filter in
lemma valid_all (L : List S) : ∃ b, ∀ j : Job L, Valid j b := by
  choose b hb using valid_one (L := L)
  obtain ⟨u, hu⟩ := exists_ultrafilter_le (atTop (α := Job L))
  choose c hc using show ∀ l, ∃ x, ∃ᶠ j in u, x = b j l from fun l ↦
    frequently_exists.mp (Eventually.frequently (by simp))
  refine ⟨c, fun j ↦ ?_⟩
  have e : ∀ᶠ k in u, ∀ l ∈ j.req, c l = b k l :=
    (eventually_all_finset _).mpr fun l _ ↦ Ultrafilter.frequently_iff_eventually.mp (hc l)
  obtain ⟨k, le, h⟩ := (Eventually.and (hu (eventually_ge_atTop j)) e).exists
  exact Valid.desc le (hb k) h

structure Packet (b : L.L → Bool) (j : Job L) where
  E : PolynomialModel R p
  π : E ⟶ S.obj j.i
  leg (l) (h : l ∈ j.req) : E ⟶ (L.task l).S (b l)
  sq (l) (h : l ∈ j.req) :
    leg l h ≫ (L.task l).f (b l) = π ≫ S.map (j.ready h)
  lift {X : PolynomialModel R p} (f : X ⟶ S.obj j.i)
    (k : ∀ l, l ∈ j.req → (X ⟶ (L.task l).S (b l))) :
    (∀ l h, k l h ≫ (L.task l).f (b l) = f ≫ S.map (j.ready h)) →
    ∃ g : X ⟶ E, g ≫ π = f ∧ ∀ l h, g ≫ leg l h = k l h
  uniq {X : PolynomialModel R p} {f g : X ⟶ E} : f ≫ π = g ≫ π →
    (∀ l h, f ≫ leg l h = g ≫ leg l h) → f = g

private lemma paste {I : Type} [DecidableEq I] {s : Finset I} {i : I} (hi : i ∉ s)
    {F : I → Type} (x : F i) (y : ∀ l ∈ s, F l) :
    ∃ z : ∀ l ∈ insert i s, F l, z i (Finset.mem_insert_self ..) = x ∧
      ∀ l h, z l (Finset.mem_insert_of_mem h) = y l h :=
  ⟨fun l hl ↦ if h : i = l then h ▸ x else y l ((Finset.mem_insert.mp hl).resolve_left (Ne.symm h)),
    by simp, fun l hl ↦ dite_eq_right (by rintro rfl; contradiction)⟩

lemma packet (b : L.L → Bool) (j : Job L) : Nonempty (Packet b j) := by
  classical
  obtain ⟨i, s, rd⟩ := j
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨S.obj i, 𝟙 _, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp, fun f _ _ ↦ ⟨f, Category.comp_id f, by simp⟩,
      fun e _ ↦ by simpa using e⟩⟩
  | @insert r s hrs ih =>
    have hr := Finset.mem_insert_self r s
    obtain ⟨P⟩ := ih (fun h ↦ rd (Finset.mem_insert_of_mem h))
    obtain ⟨Y, k, a, pb⟩ := exists_PB ((L.task r).gs (b r)) (P.π ≫ S.map (rd hr))
    obtain ⟨m, mr, ms⟩ := paste (F := fun l ↦ Y ⟶ (L.task l).S (b l))
      hrs k (fun l h ↦ a ≫ P.leg l h)
    refine ⟨⟨Y, a ≫ P.π, m, ?_, ?_, ?_⟩⟩
    · intro l hl
      rw [Category.assoc]
      rcases Finset.mem_insert.mp hl with rfl|h
      · rw [mr]; exact pb.w
      · rw [ms l h, Category.assoc, P.sq]
    · intro X f z w
      obtain ⟨u, hu, hu'⟩ := P.lift f (fun l h ↦ z l (Finset.mem_insert_of_mem h))
        (fun l h ↦ w l (Finset.mem_insert_of_mem h))
      obtain ⟨v, hv, hv'⟩ := pb.isPullback.exists_lift (z r hr) u (by
        rw [w, ← Category.assoc, hu])
      refine ⟨v, by rw [← Category.assoc, hv', hu], ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · rw [mr, hv]
      · rw [ms l h, ← Category.assoc, hv', hu']
    · intro X f g e e'
      refine pb.isPullback.hom_ext (by rw [← mr]; exact e' r hr) (P.uniq ?_ ?_)
      · rwa [Category.assoc, Category.assoc]
      · intro l h
        rw [Category.assoc, Category.assoc, ← ms]
        exact e' _ _

lemma step (S : A.Stage) : ∃ T, Nonempty (Step S T) := by
  obtain ⟨L⟩ := start S
  obtain ⟨b, hb⟩ := valid_all L
  let P := fun j ↦ (packet b j).some
  choose g e w using fun {i j : Job L} (h : i ≤ j) ↦
    (P i).lift ((P j).π ≫ S.map h.1) (fun l hl ↦ (P j).leg l (h.2 hl))
      (by intro l hl;rw [Category.assoc, S.comp, (P j).sq])
  let T : A.Stage := {
    I := Job L
    obj := fun j ↦ (P j).E
    map := g
    root := fun j ↦ (P j).π ≫ S.root j.i
    supported := by
      intro j
      obtain ⟨X, f, hf, lifts⟩ := hb j
      choose k hk using lifts
      obtain ⟨v, hv, -⟩ := (P j).lift f k hk
      exact ⟨X, v, by rwa [← Category.assoc, hv]⟩
    id := fun i ↦ (P i).uniq (by rw [e, S.id, Category.comp_id, Category.id_comp])
      (by intro l h;rw [w, Category.id_comp])
    comp := by
      rintro i j k h h'
      apply (P i).uniq
      · rw [Category.assoc, e, ← Category.assoc, e, Category.assoc, S.comp, e]
      · intro l hl;rw [Category.assoc, w, w, w]
    w := by intro i j h; rw [← Category.assoc, e, Category.assoc, S.w] }
  refine ⟨T, ⟨⟨Job.i, fun _ _ h ↦ h.1, ready_empty, fun j ↦ (P j).π, e, fun _ ↦ rfl, ?_⟩⟩⟩
  intro i t
  obtain ⟨l, h, u⟩ := L.rich t
  let j : Job L := ⟨L.src l, {l}, by simp⟩
  have hl : l ∈ j.req := Finset.mem_singleton_self _
  refine ⟨j, h, u _ _ ⟨b l, (P j).leg l hl, ?_⟩⟩
  rw [(P j).sq]
  exact (congrArg (fun f ↦ (P j).π ≫ f) (S.id j.i)).trans (Category.comp_id _)

end Build

/-! ## Combining steps -/

structure Run (A : Activity D) where
  stage : ℕ → A.Stage
  step : ∀ n, Step (stage n) (stage (n+1))

lemma run (A : Activity D) : Nonempty (Run A) := by
  choose next h using fun S : A.Stage ↦ Build.step S
  let stage := Nat.rec (motive := fun _ ↦ A.Stage) A.start_stage.some (fun _ ↦ next)
  exact ⟨⟨stage, fun n ↦ (h _).some⟩⟩

namespace Run

variable (r : Run A)

/-- Transition across stages. -/
def Trans {m n : ℕ} (h : m ≤ n) (i : (r.stage m).I) :
    ∀ (j : (r.stage n).I), ((r.stage n).obj j ⟶ (r.stage m).obj i) → Prop :=
  Nat.leRec (motive := fun n _ ↦ ∀ j : (r.stage n).I, ((r.stage n).obj j ⟶ (r.stage m).obj i) → Prop)
    (fun j f ↦ ∃ w : i ≤ j, f = (r.stage m).map w)
    (fun {n} _ ih j f ↦ ∃ g, ih ((r.step n).π j) g ∧ f = (r.step n).prev j ≫ g)
    h

variable {r}
variable {m n k : ℕ} {i : (r.stage m).I} {j : (r.stage n).I} {h : m ≤ n}
  {f : (r.stage n).obj j ⟶ (r.stage m).obj i}

lemma same {j : (r.stage m).I} {f : (r.stage m).obj j ⟶ (r.stage m).obj i} :
    r.Trans (le_refl m) i j f ↔ ∃ w : i ≤ j, f = (r.stage m).map w := by
  rw [Trans, Nat.leRec_self]

lemma more (h : m ≤ n) {j : (r.stage (n+1)).I} {f : (r.stage (n+1)).obj j ⟶ (r.stage m).obj i} :
    r.Trans (Nat.le.step h) i j f ↔
      ∃ g, r.Trans h i ((r.step n).π j) g ∧ f = (r.step n).prev j ≫ g := by
  rw [Trans, Nat.leRec_succ (h1 := h)]
  rfl

lemma Trans.mono (t : r.Trans h i j f) {j' : (r.stage n).I} (w : j ≤ j') :
    r.Trans h i j' ((r.stage n).map w ≫ f) := by
  induction h with
  | refl =>
    obtain ⟨u, rfl⟩ := same.mp t
    exact same.mpr ⟨u.trans w, (r.stage m).comp u w⟩
  | @step n h ih =>
    obtain ⟨g, tg, rfl⟩ := (more h).mp t
    exact (more h).mpr ⟨_, ih tg ((r.step n).mono w), by
      rw [← Category.assoc, (r.step n).sq, Category.assoc]⟩

lemma Trans.after (t : r.Trans h i j f) {e : n ≤ k} {l : (r.stage k).I} {g}
    (u : r.Trans e j l g) :
    r.Trans (h.trans e) i l (g ≫ f) := by
  induction e with
  | refl =>
    obtain ⟨w, rfl⟩ := (same (i:=j)).mp u
    exact t.mono w
  | step e ih =>
    obtain ⟨g', u', rfl⟩ := (more e).mp u
    exact (more (h.trans e)).mpr ⟨_, ih u', Category.assoc ..⟩

lemma Trans.uniq (t : r.Trans h i j f) {g} (u : r.Trans h i j g) : f = g := by
  induction h with
  | refl =>
    obtain ⟨_, rfl⟩ := same.mp t
    obtain ⟨_, rfl⟩ := same.mp u
    rfl
  | step h ih =>
    obtain ⟨f', t', rfl⟩ := (more h).mp t
    obtain ⟨g', u', rfl⟩ := (more h).mp u
    rw [ih t' u']

lemma Trans.w (t : r.Trans h i j f) :
    f ≫ (r.stage m).root i = (r.stage n).root j := by
  induction h with
  | refl =>
    obtain ⟨w, rfl⟩ := same.mp t
    exact (r.stage m).w w
  | @step n h ih =>
    obtain ⟨_, t', rfl⟩ := (more h).mp t
    rw [Category.assoc, ih t', (r.step n).w]

lemma forward (i : (r.stage m).I) (h : m ≤ n) :
    ∃ j f, r.Trans h i j f := by
  induction h with
  | refl => exact ⟨i, _, same.mpr ⟨le_rfl, rfl⟩⟩
  | @step n h ih =>
    obtain ⟨j, f, t⟩ := ih
    obtain ⟨k, rfl⟩ := (r.step n).surj j
    exact ⟨k, _, (more h).mpr ⟨f, t, rfl⟩⟩

variable (r) in
structure Moment where
  n : ℕ
  i : (r.stage n).I

variable {x y z : r.Moment}

instance : Nonempty r.Moment := ⟨⟨0, Classical.ofNonempty⟩⟩

instance : Preorder r.Moment where
  le x y := ∃ (h : x.n ≤ y.n), ∃ f, r.Trans h x.i y.i f
  le_refl _ := ⟨le_rfl, _, same.mpr ⟨le_rfl, rfl⟩⟩
  le_trans := by
    rintro x y z ⟨_, _, t⟩ ⟨_, _, u⟩; exact ⟨_, _, t.after u⟩

instance : IsDirectedOrder r.Moment where
  directed x y := by
    obtain ⟨i, _, t⟩ := forward x.i (le_max_left _ y.n)
    obtain ⟨j, _, u⟩ := forward y.i (le_max_right x.n _)
    obtain ⟨k, a, b⟩ := exists_ge_ge i j
    exact ⟨⟨_, k⟩, ⟨_, _, t.mono a⟩, ⟨_, _, u.mono b⟩⟩

end Run

lemma schedule (A : Activity D) :
    ∃ S : A.Stage, ∀ (i : S.I) (t : A.Task (S.obj i)),
      ∃ j, ∃ h : i ≤ j, A.solved t (S.map h) := by
  obtain ⟨r⟩ := A.run
  choose h g hg using show ∀ ⦃x y : r.Moment⦄, x ≤ y →
    ∃ h, ∃ g, r.Trans h x.i y.i g from fun _ _ t ↦ t
  let S : A.Stage := {
    I := r.Moment
    obj x := (r.stage x.n).obj x.i
    map := @g
    root x := (r.stage x.n).root x.i
    supported x := (r.stage x.n).supported x.i
    id x := (hg _).uniq (Run.same.mpr ⟨le_rfl, ((r.stage x.n).id _).symm⟩)
    comp a b := ((hg a).after (hg b)).uniq (hg _)
    w e := (hg e).w
  }
  refine ⟨S, ?_⟩
  rintro ⟨n, i⟩ t
  obtain ⟨j, a, sol⟩ := (r.step n).solve t
  have tr : r.Trans (Nat.le_succ n) i j ((r.step n).prev j ≫ (r.stage n).map a) :=
    (Run.more le_rfl).mpr ⟨_, Run.same.mpr ⟨a, rfl⟩, rfl⟩
  have e : (⟨n, i⟩ : S.I) ≤ ⟨n+1, j⟩ := ⟨_, _, tr⟩
  refine ⟨_, e, ?_⟩
  change A.solved t (g e)
  rwa [(hg e).uniq tr]

end Activity

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

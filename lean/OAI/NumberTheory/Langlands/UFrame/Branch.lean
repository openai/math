module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Branching of an ultrafilter

An iteration `i∈U`, followed by sampling in a fiber `j∈over(i)`,
resulting in a single unstructured sample `j∈V`. Assume a function
`base` recovers `i` (almost everywhere in each fiber). Thus we can also
assemble independent choices in fibers into one choice on V.

For renamed indices throughout iterative specialization,
without changing index layouts or introducing separate reindexing cases;
akin to `Epoch`. More flexible than tying specialization to a literal
sigma-type decomposition via `UFrame.bind`. See `Bridges` for squares.
-/

@[expose] public section
open Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I J K : Type}

/-- A branching of U into V. -/
structure Branch (U : UFrame I) (V : UFrame J) where
  base : J → I
  over : I → UFrame J
  back (i) : ∀ᶠ j in (over i).f, base j = i
  eventually_iff {P : J → Prop} :
    (∀ᶠ j in V.f, P j) ↔ ∀ᶠ i in U.f, ∀ᶠ j in (over i).f, P j

namespace Branch

variable {U : UFrame I} {V : UFrame J} {W : UFrame K}

section
variable (p : U.Branch V)

/-- Run p after sampling in a different outer frame. -/
def after (D : UFrame I) : UFrame J := ⟨D.ultra.bind fun i => (p.over i).ultra⟩

lemma eventually_after_iff {D : UFrame I} {P : J → Prop} :
    (∀ᶠ j in (p.after D).f, P j) ↔ ∀ᶠ i in D.f, ∀ᶠ j in (p.over i).f, P j := .rfl

lemma tendsto_after (D : UFrame I) : Tendsto p.base (p.after D).f D.f := by
  intro S H
  apply p.eventually_after_iff.mpr
  filter_upwards [H] with i hi
  exact (p.back i).mono fun j hj => show p.base j ∈ S by rwa [hj]

lemma tendsto : Tendsto p.base V.f U.f := fun _ H =>
  p.eventually_iff.mpr (p.tendsto_after _ H)

abbrev reindex : V.Reindex U := ⟨p.base,p.tendsto⟩

lemma assemble {P : I → J → Prop} :
    (∀ᶠ j in V.f, P (p.base j) j) ↔ ∀ᶠ i in U.f, ∀ᶠ j in (p.over i).f, P i j := by
  rw [p.eventually_iff]
  refine eventually_congr (.of_forall fun i => eventually_congr ?_)
  filter_upwards [p.back i] with _ h
  rw [h]

lemma limits {X : Type*} {l : Filter X} {g : J → X}
    (h : ∀ᶠ i in U.f, Tendsto g (p.over i).f l) : Tendsto g V.f l :=
  fun _ H => p.eventually_iff.mpr (h.mono fun _ hi => hi H)

open Classical in
/-- Extend a family into each fiber for the purpose of evaluating it in that fiber.
The family types can depend on the index *and* its projection to base.
Main API: after fixing i, to check any eventual property in that fiber,
take j with `p.base j = i`, substitute i, then use `slice_base`. -/
def slice (X : I → J → Type*) [∀ i j, Nonempty (X i j)] (x : ∀ j, X (p.base j) j)
    (i : I) (j : J) : X i j :=
  if h : p.base j = i then h ▸ x j else Classical.ofNonempty

@[simp]
lemma slice_base (X : I → J → Type*) [∀ i j, Nonempty (X i j)]
    (x : ∀ j, X (p.base j) j) (j) :
    p.slice X x (p.base j) j = x j := by simp [slice]

lemma slice_of_base (X : I → J → Type*) [∀ i j, Nonempty (X i j)]
    (x : ∀ i j, X i j) (i) :
    ∀ᶠ j in (p.over i).f, p.slice X (fun j => x _ j) i j = x i j := by
  filter_upwards [p.back i] with _ h
  subst i
  simp

end

lemma ext {p q : U.Branch V} (h : ∀ j, p.base j = q.base j)
    (e : ∀ i (P : J → Prop), (∀ᶠ j in (p.over i).f, P j) ↔ ∀ᶠ j in (q.over i).f, P j) : p = q := by
  have s : p.over = q.over := by
    funext i
    have H (a b : UFrame J) : a.ultra = b.ultra → a = b := by
      cases a; cases b
      exact fun h => congrArg _ h
    apply H
    apply Ultrafilter.ext
    exact fun _ => e i _
  cases p; cases q; congr; exact funext h

@[instance_reducible] protected def id (U : UFrame I) : U.Branch U where
  base i := i
  over i := ⟨pure i⟩
  back _ := rfl
  eventually_iff := .rfl

@[instance_reducible] def trans (p : U.Branch V) (q : V.Branch W) : U.Branch W where
  base k := p.base (q.base k)
  over i := q.after (p.over i)
  back i := q.tendsto_after _ (p.back i)
  eventually_iff := q.eventually_iff.trans p.eventually_iff

lemma id_base (i) : (Branch.id U).base i = i := rfl
lemma trans_base (p : U.Branch V) (q : V.Branch W) (k) :
    (p.trans q).base k = p.base (q.base k) := rfl

lemma eventually_trans_iff (p : U.Branch V) (q : V.Branch W) {P : K → Prop} {i} :
    (∀ᶠ k in ((p.trans q).over i).f, P k) ↔
      ∀ᶠ j in (p.over i).f, ∀ᶠ k in (q.over j).f, P k := .rfl

lemma id_trans (p : U.Branch V) : (Branch.id U).trans p = p :=
  ext (fun _ => rfl) (fun _ _ => .rfl)

lemma trans_id (p : U.Branch V) : p.trans (Branch.id V) = p :=
  ext (fun _ => rfl) (fun _ _ => .rfl)

lemma trans_assoc {L : Type} {X : UFrame L} (p : U.Branch V) (q : V.Branch W)
    (r : W.Branch X) :
    (p.trans q).trans r = p.trans (q.trans r) :=
  ext (fun _ => rfl) (fun _ _ => .rfl)

variable {I' J' K' : Type} {U' : UFrame I'} {V' : UFrame J'} {W' : UFrame K'}

/-- A reindexing square from p to p', i.e. row maps taking
prime fibers back to unprimed ones. Does not assume a reindexing
of the overall frames (so works e.g. inside samples). -/
structure Bridges (p : U.Branch V) (p' : U'.Branch V') (f : I' → I) (g : J' → J) : Prop where
  base (j) : p.base (g j) = f (p'.base j)
  traces (i) : Tendsto g (p'.over i).f (p.over (f i)).f

namespace Bridges

variable {p : U.Branch V} {p' : U'.Branch V'} {f : I' → I} {g : J' → J}

lemma refl (p : U.Branch V) : p.Bridges p id id := ⟨fun _ => rfl, fun _ => tendsto_id⟩

lemma trans {I'' J'' : Type} {U'' : UFrame I''} {V'' : UFrame J''}
    {p'' : U''.Branch V''} {f' : I'' → I'} {g' : J'' → J'}
    (a : p.Bridges p' f g) (b : p'.Bridges p'' f' g') :
    p.Bridges p'' (f ∘ f') (g ∘ g') where
  base j := (a.base _).trans (congrArg f (b.base j))
  traces i := (a.traces _).comp (b.traces i)

lemma after (a : p.Bridges p' f g) {D : UFrame I} {D' : UFrame I'}
    (h : Tendsto f D'.f D.f) : Tendsto g (p'.after D').f (p.after D).f := by
  intro S hup
  exact p'.eventually_after_iff.mpr ((h.eventually (p.eventually_after_iff.mp hup)).mono
    fun i hi => a.traces i hi)

lemma tendsto (a : p.Bridges p' f g) (h : Tendsto f U'.f U.f) : Tendsto g V'.f V.f :=
  fun _ hup => p'.eventually_iff.mpr (a.after h (p.eventually_iff.mp hup))

lemma seq {q : V.Branch W} {q' : V'.Branch W'} {m : K' → K}
    (a : p.Bridges p' f g) (b : q.Bridges q' g m) :
    (p.trans q).Bridges (p'.trans q') f m where
  base k := (congrArg p.base (b.base k)).trans (a.base _)
  traces i := b.after (a.traces i)

end Bridges

/-- Standard iteration. -/
@[instance_reducible]
def left (U : UFrame I) {M : I → Type} (D : ∀ i, UFrame (M i)) :
    U.Branch (U.bind D) where
  base := Sigma.fst
  over i := ⟨(D i).ultra.map (Sigma.mk i)⟩
  back i := show ∀ᶠ _ in (D i).f, i=i from Eventually.of_forall fun _ => rfl
  eventually_iff := .rfl

lemma eventually_left_iff {M : I → Type} (D : ∀ i, UFrame (M i)) {P : Sigma M → Prop} {i} :
    (∀ᶠ j in ((left U D).over i).f, P j) ↔ ∀ᶠ m in (D i).f, P ⟨i,m⟩ := .rfl

lemma Bridges.left {M : I → Type} {M' : I' → Type}
    (D : ∀ i, UFrame (M i)) (D' : ∀ i, UFrame (M' i)) (f : I' → I)
    {g : ∀ i, M' i → M (f i)} (h : ∀ i, Tendsto (g i) (D' i).f (D (f i)).f) :
    (Branch.left U D).Bridges (Branch.left U' D') f (fun x => ⟨_,g x.1 x.2⟩) :=
  ⟨fun _ => rfl, fun i _ hi =>
   (h i).eventually ((eventually_left_iff D).mp hi)⟩

end Branch
end OAI.NumberTheory.Langlands.UFrame

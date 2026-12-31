module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Starting an episode

Spelling out how to get an `Episode` from arbitrary schedules,
a single microscopic regime etc., without having to assume terrain
hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Topology.Langlands

open Filter Anchor FieldSetup Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I : Type} {b : Banner l a}

private lemma season (ord : a.Ordinary)
    (neutral : Neutral l.perm (a.profile false).word) (z : S.Timbre p)
    (std : ∀ i, ∃ x hx, z i = Tag.standard p x hx) :
    (⟨a, z⟩ : l.Quake).InSeason where
  legal := ⟨fun s => by
    change Neutral l.perm ((a.order s).map a.step)
    rw [show a.order s = a.order false from by cases s; exact rfl; exact ord.symm]
    exact neutral, Or.inl ord⟩
  standard := std
  openQ := Or.inl ord
  divided := Or.inl ord

/-- Any chip sets and schedule, common tags as a function of year, microscope regime. -/
def start (U : UFrame I) (X Y : Badges) (x : Badge → Chip)
    (s : I → Schedule S.clock) (s₀ : Schedule S.clock)
    (z : I → S.Timbre p) (z₀ : S.Timbre p)
    (m : I → Micro) :
    Episode I l a where
  U := U
  X := X
  Y := Y
  A := X ∪ Y
  r := ⟨x, fun i => ⟨fun _ => m i, fun _ => 0⟩, s, s₀, fun i => ⟨fun _ => z i⟩, ⟨fun _ => z₀⟩⟩

variable {U : UFrame I} {X Y : Badges} {x : Badge → Chip}
    {s : I → Schedule S.clock} {s₀ : Schedule S.clock}
    {z : I → S.Timbre p} {z₀ : S.Timbre p}
    {m : I → Micro} {C : Set S.clock.Color}

lemma start_valid (ord : a.Ordinary)
    (neutral : Neutral l.perm (a.profile false).word)
    (ne : b.x ≠ b.z) (left : X.slots = {b.x}) (right : Y.slots = {b.z})
    (cp : Daylight.Compact p a C)
    (color : ∀ d ∈ X ∪ Y, s₀.color d.col ∈ C)
    (lim : Schedule.Limit U (X ∪ Y) s s₀)
    (std : ∀ i, ∃ v hv, z₀ i = Tag.standard p v hv)
    (tags : ∀ t : ℝ, ∀ᶠ i in U.f, TagSynch t (z i) z₀)
    (large : Tendsto (fun i => (m i).M) U.f atTop)
    (royal : Royal U (X ∪ Y) x (fun i _ => m i))
    (exponents : ∀ d ∈ X ∪ Y, ∀ e ∈ X ∪ Y, d.slot = e.slot → d ≠ e →
      (x d).expo ≠ (x e).expo) :
    (start U X Y x s s₀ z z₀ m).Valid b C := by
  have season := season ord neutral z₀ std
  refine {
    ci := BigMicro.ci (m := m) large
    valid := {
      legal := fun _ _ => season.legal
      standard := fun _ _ => season.standard
      v := fun _ _ j t => (tags t).mono fun i h => h j
      strict := ?_
      s := lim
      flight := ⟨fun _ _ => large, ?_, royal⟩
    }
    season := fun _ _ => season
    partition := ⟨ne, ⟨?_, rfl⟩, left, right⟩
    color := color
    same := Eventually.of_forall fun _ => rfl
  }
  · intro d hd
    beta_reduce
    rw [show ∀ f, a.order f = a.order false from fun f => by cases f; exact rfl; exact ord.symm]
    exact cp.2 _ (color d hd)
  · intro d hd e he eq distinct
    rcases (exponents d hd e he eq distinct).lt_or_gt with lt | lt
    · exact Or.inl (.inl ⟨rfl, lt⟩)
    · exact Or.inr (.inl ⟨rfl, lt⟩)
  · refine Finset.disjoint_left.mpr (fun {d} dl dr => ne ?_)
    have hl : d.slot ∈ X.slots := Finset.mem_image_of_mem _ dl
    have hr : d.slot ∈ Y.slots := Finset.mem_image_of_mem _ dr
    rw [left, Finset.mem_singleton] at hl
    rw [right, Finset.mem_singleton] at hr
    exact hl.symm.trans hr

lemma start_mild (left : ∃ d ∈ X, (x d).expo < 1) (right : ∃ d ∈ Y, (x d).expo < 1) :
    Mild (l := l) (a := a) (start U X Y x s s₀ z z₀ m) :=
  ⟨⟨fun _ _ _ => rfl, left⟩, ⟨fun _ _ _ => rfl, right⟩⟩

lemma start_timed {n : Bower l a} {t : Mode n} {H : ℝ}
    (tags : ∀ g : ℝ, ∀ᶠ i in U.f, TagSynch g (z i) z₀)
    (ok : t.OK H z₀) :
    b.Timed t H U (start U X Y x s s₀ z z₀ m).r.v := by
  filter_upwards [tags t.d, tags H] with i hi hi'
  exact ⟨hi.trans ok.1, fun _ hu => hi'.trans (ok.2 _ hu)⟩

open _root_.MeasureTheory

/-- The jet quantifier includes through-node positive plaque orders:
already for the first slot, in **any** timed episode.
Comes with strictly positive rent at all positive orders.
-/
lemma activation [HaveLocale] {n : Bower l a} (ok : n.Supports b)
    (co : IsCO (l.dayK b.root)) (w : ∀ i, 0 < b.w i)
    {v : I → Venue l (fun _ => a)} {t : Mode n} {H}
    (time : b.Timed t H U v) :
    ∃ f : Fleck v b.x, f.FirstLight U b.root ∧ f.blot.w = b.w ∧
      0 < f.blot.area ∧ ∀ j > (0 : ℝ), 0 < f.blot.rent j := by
  let := l.action
  let d : MGL.AutoSpace S.n F := Classical.ofNonempty
  obtain ⟨P, hp, one, _, reads⟩ := l.geometry_OK.open_tiny co d univ_mem
  let := l.geometry_OK.isHaarMeasure
  let x : Blot S := ⟨b.w, P, d⟩
  have pos : 0 < x.area := by
    change 0 < ((Offset.Haar S.n F S.b) P).toReal
    exact ENNReal.toReal_pos (hp.measure_pos _ ⟨_, one⟩).ne' P.isJordan.measure_lt_top.ne
  refine ⟨⟨x, fun i => some (n.cm n.base _)⟩, ⟨reads, t.d, t.pos, ?_⟩, rfl, pos, ?_⟩
  · filter_upwards [time] with i hi
    refine ⟨_, Option.mem_some.mpr rfl, ?_⟩
    rw [ok.root]
    exact n.toCradle.synch hi.1.symm _
  · intro j hj
    change 0 < x.rent j
    have := x.jac_pos w
    unfold Blot.rent
    positivity

/-! ### Also a Pressure run

The same experiment, on either slot (or the pair), is a positive-word
Pressure input.
-/

section Run

variable {r : Station I l (fun _ => a)} {A : Badges}
    (ord : a.Ordinary) (ne : A.Nonempty) (h : r.Valid U A)

def runWord : PressureRoots.Word l where
  a := A
  shape _ := a
  x := r.x
  s := r.s0
  v := r.v0
  nonempty := ne
  strict := h.strict
  gallery z hz := ⟨(h.legal z hz).neutral, h.standard z hz, Or.inl ord⟩

/-- Its `station` is the original `r` for the experiments of `start`
(using constant micro lens). -/
def runAt : PressureRoots.Run I (runWord ord ne h) :=
  ⟨r.micro, r.s, r.v⟩

lemma runAt_valid : (runAt ord ne h).Valid U.f where
  flight V le := by
    have : V = U := congrArg UFrame.mk <|
      show V.ultra = U.ultra from Ultrafilter.coe_le_coe.mp le
    subst V
    exact h.flight
  depth := h.v
  side := h.s.side
  color := h.s.color
  reference := h.s.reference
  score := h.s.score

end Run

lemma station_start (ord : a.Ordinary) {A : Badges} (ne : A.Nonempty)
    (h : (start (l := l) (a := a) U X Y x s s₀ z z₀ m).r.Valid U A) :
    (runAt ord ne h).station = (start U X Y x s s₀ z z₀ m).r := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Stack

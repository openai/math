module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Wedge
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Preflight


/-!
# Laying out bills by packets or by banks
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace Setup
open Lab EN Real Compression Bays

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {s : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {t : Tuner} {G : Geo K}

variable (q : Setup A t h s)

/-- One packet, products by slots in the finite cell. -/
abbrev chain (b : q.R.Packet) : q.R.Row b → Lab finiteKit :=
  Mixer.letters (q.R.Ax h b) t s _

abbrev bundle (b : q.R.Packet) := Lab.fpi (q.chain b)
abbrev repet (b : q.R.Packet) := A (q.R.rate b)
abbrev geo (G : Geo K) (b : q.R.Packet) := G.pull (q.repet b)
abbrev Index := Option q.g.Color

/-- Slot states (same as physical states by pull). -/
abbrev Voices (G : Geo K) := ∀ j, State G (q.letter j)
abbrev Chorus (G : Geo K) := ∀ b, State (q.geo G b) (q.bundle b)
abbrev Track (G : Geo K) := ∀ i, State G (q.bank i)

variable {q}

/-- Packets vs banks. -/
def send (x : q.Voices G) : q.Chorus G :=
  fun b => tensPi (.fpi (q.chain b)) fun j => x ⟨b,j⟩

def store (x : q.Voices G) : q.Track G :=
  fun i => tensPi (q.letters i) fun j => x j.val

def pool (x : q.Track G) : State G q.work := tensPi q.banks x

lemma send_zero : send (0 : q.Voices G) = 0 := funext fun _ => tensPi_zero _
lemma store_zero : store (0 : q.Voices G) = 0 := funext fun _ => tensPi_zero _
lemma pool_zero : pool (0 : q.Track G) = 0 := tensPi_zero _

lemma pool_dist (x y : q.Track G) :
    dist (pool x) (pool y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := dist_tensPi _ _ _

abbrev Circuit (q : Setup A t h s) := ∀ b, Gate (q.bundle b) (q.bundle b)

/-- Reading a probe before the circuit. -/
def before (e : q.Circuit) (x : q.Chorus G) : q.Chorus G :=
  fun b => push (e b).symm (x b)

/-- Reconciling banks and packets. -/
structure Backdrop (G : Geo K) (e : q.Circuit) where
  all : q.Chorus G → State G q.work
  pick (i : q.Index) : Gate (q.bank i) (q.bank i)
  dist_sq (x y) : dist (all x) (all y) ^ 2 = ∑ b, dist (x b) (y b) ^ 2
  direct (x) : all (send x) = pool (store x)
  via (x) : all (before e (send x)) = pool (fun i => push (pick i) (store x i))
  idle (x : State G (q.bank none)) : push (pick none) x = x

lemma Backdrop.zero {e : q.Circuit} (d : Backdrop G e) : d.all 0 = 0 := by
  rw [← send_zero,d.direct,store_zero,pool_zero]

namespace Wall

variable (q)

abbrev color (b) (j : q.R.Row b) := q.g.group ⟨b,j⟩
abbrev cell (b : q.R.Packet) (i : q.Index) := Wedge.cell (color q b) (q.chain b) i

abbrev Grid (G : Geo K) := ∀ b i, State (q.geo G b) (cell q b i)

variable {q}

def slate (x : q.Voices G) : Grid q G :=
  fun b => Wedge.tilt (color q b) (A:=q.chain b) (fun j => x ⟨b,j⟩)

def file (y : Grid q G) : q.Chorus G :=
  fun b => tensPi (Wedge.parts (color q b) (q.chain b)) (y b)

lemma slate_file (x : q.Voices G) : file (slate x) = send x :=
  funext fun _ => Wedge.nest ..

abbrev input (q : Setup A t h s) := pack fun b => q.repet b (q.bundle b)
def rope (x : q.Chorus G) : State G (input q) := tensPi (.pack _) fun b => repeated (x b)

abbrev desk (q : Setup A t h s) (i : q.Index) := pack fun b => q.repet b (cell q b i)
def column (x : Grid q G) (i) : State G (desk q i) :=
  tensPi (.pack _) fun b => repeated (x b i)

abbrev Edges (q : Setup A t h s) := ∀ i, Gate (desk q i) (q.bank i)
def draw (g : Edges q) (x : Grid q G) : q.Track G :=
  fun i => push (g i) (column x i)

private def colEquiv (q : Setup A t h s) (i : q.Index) :
    (Σ b, RowOf (color q b) i) ≃ q.g.Part i where
  toFun j := ⟨⟨j.1,j.2.val⟩,j.2.prop⟩
  invFun j := ⟨j.val.1,⟨j.val.2,j.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma edges (q : Setup A t h s) (G : Geo K) :
    ∃ g : Edges q, ∀ x : q.Voices G, draw g (slate x) = store x := by
  have eq (i) :
      mark (fun _ : q.Voices G => G) _ (fun x => column (slate x) i) =
        mark _ _ (fun x => store x i) := by
    simp only [column,slate,Wedge.tilt,store,mark_tensPi,mark_repeatedPi]
    exact (Fintype.prod_sigma' _).symm.trans <| (colEquiv q i).prod_comp
      (fun j => mark (fun _ : q.Voices G => G) _ (fun x => x j.val))
  choose g hg using fun i => mark_eq.mp (eq i)
  exact ⟨g,fun _ => funext (fun i => hg i _)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma entry (G : Geo K) (g : Edges q) :
    ∃ l : Gate (input q) q.work,
      ∀ x : Grid q G, push l (rope (file x)) = pool (draw g x) := by
  refine (mark_eq (g:=fun _ => G)).mp ?_
  simp only [rope,file,pool,draw,column,mark_tensPi,mark_repeatedPi,mark_push]
  exact Finset.prod_comm

abbrev LocalEdges (q : Setup A t h s) := ∀ b i, Gate (cell q b i) (cell q b i)

def gate (g : Edges q) (e : LocalEdges q) (i) : Gate (q.bank i) (q.bank i) :=
  (g i).symm.trans <| ((Parts.pack _).congrGate (.pack _)
    (fun b => (q.repet b).gate (e b i))).trans (g i)

def apply (e : LocalEdges q) (x : Grid q G) : Grid q G :=
  fun b i => push (e b i) (x b i)

lemma gate_draw (g : Edges q) (e : LocalEdges q) (x : Grid q G) (i) :
    push (gate g e i) (draw g x i) = draw g (apply e x) i := by
  rw [gate,push_trans,draw,push_symm_push,push_trans,column,push_tensPi]
  rfl


lemma gate_idle (g : Edges q) (e : LocalEdges q) (i)
    (hi : ∀ b, e b i = Gate.refl _) (x : State G (q.bank i)) :
    push (gate g e i) x = x := by
  let p := Parts.pack (fun b => q.repet b (cell q b i))
  have eq : p.congrGate p (fun _ => .refl _) = .refl _ := by
    ext j : 1
    exact p.eq_of_get_eq fun b => by rw [p.get_congrGate]; rfl
  simp only [gate,hi,KitFun.gate_refl]
  rw [eq,push_trans,push_trans,push_refl,push_push_symm]

lemma backdrop (G : Geo K) (c : q.Circuit) (e : LocalEdges q)
    (he : ∀ x : Grid q G, before c (file x) = file (apply e x))
    (idle : ∀ b, e b none = Gate.refl _) :
    Nonempty (Backdrop G c) := by
  obtain ⟨g,hg⟩ := edges q G
  obtain ⟨l,hl⟩ := entry G g
  refine ⟨fun x => push l (rope x),gate g e,fun x y => ?_,fun x => ?_,fun x => ?_,
    gate_idle g e none idle⟩
  · rw [dist_push, rope, rope, dist_tensPi]
    rfl
  · rw [← slate_file, hl,hg]
  · rw [← slate_file, he, hl, ← hg]
    simp only [gate_draw]

end Wall


open Wall in
lemma backdrop (G : Geo K) {u : ℝ} {P : q.R.Plan q.g} (fit : P.Fits q.level s u)
    {c : q.Circuit} (hc : ∀ b, Mixer.Routed (P.early b) (c b)) :
    Nonempty (Backdrop G c) := by
  have tie b : Wedge.Ties (P.early b) (color q b) := by
    intro j k h
    by_cases hj : j = k
    · exact congrArg _ hj
    obtain ⟨i,hi,hi'⟩ := fit.inside hj h
    exact hi.trans hi'.symm
  choose e he idle using fun b =>
    Wedge.route (G:=q.geo G b) _ (hc b) (tie b)
  refine Wall.backdrop G c e (fun x => funext fun b => he b (x b)) fun b =>
    idle b _ (fun j hj k h => ?_)
  constructor
  · by_contra ne
    obtain ⟨i,hi,_⟩ := fit.inside h ne
    nomatch hj.symm.trans hi
  · by_contra ne
    obtain ⟨i,_,hi⟩ := fit.inside h.symm ne
    nomatch hj.symm.trans hi

end Setup
end OAI.NumberTheory.Langlands.LatticeModifications.Rates

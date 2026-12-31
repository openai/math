module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourAxle

/-!
# Programming the tours

Static per-lane commands taking stock edge data to individual hops
by operations (e.g. duality or frobenius) with known rates. Also
per-lane operation to apply to the tail edges.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr
variable {p : Nat.Primes} {n : ℕ} {E L σ : Type} {W : World} {F : Fuel}
  {X : Sheet p} {r b : ℝ}

structure Move (p : Nat.Primes) (n : ℕ) (E : Type) where
  post : Post p n E → Post p n E
  lat : Lat p n E → Lat p n E
  rate : ℝ
  nn : 0 ≤ rate
  src x : (post x).src = lat x.src
  dst x : (post x).dst = lat x.dst
  key {x y} : x.step = y.step → (post x).step = (post y).step
  good {x b} : x.Good b → (post x).Good (b * rate)
  volt {x b} : x.Good b → (post x).volt = rate * x.volt
  link {r x y} : Post.Link r x y → Post.Link (r * rate) (post x) (post y)
  lit {X : Sheet p} {x} : Post.Lit X x → Post.Lit X (post ∘ x)
  gleam {X : Sheet p} {a} : Gleam X a → Gleam X (lat ∘ a)

namespace Move

def stay : Move p n E where
  post := id
  lat := id
  rate := 1
  nn := zero_le_one
  src _ := rfl
  dst _ := rfl
  key h := h
  good h := by simpa
  volt _ := (one_mul _).symm
  link h := by simpa
  lit h := h
  gleam h := h

variable (a c : Move p n E) (i : L)

def comp : Move p n E where
  post := a.post ∘ c.post
  lat := a.lat ∘ c.lat
  rate := a.rate * c.rate
  nn := mul_nonneg a.nn c.nn
  src x := by simp [src]
  dst x := by simp [dst]
  key h := a.key (c.key h)
  good h := by rw [mul_comm a.rate, ← mul_assoc]; exact a.good (c.good h)
  volt h := by rw [Function.comp_apply, a.volt (c.good h), c.volt h, mul_assoc]
  link h := by rw [mul_comm a.rate, ← mul_assoc]; exact a.link (c.link h)
  lit h := a.lit (c.lit h)
  gleam h := a.gleam (c.gleam h)

lemma trail {u v l} (h : Post.Trail u l v) :
    Post.Trail (a.lat u) (l.map a.post) (a.lat v) := by
  induction l generalizing u with
  | nil => simpa [Post.Trail] using congrArg a.lat h
  | cons x l ih =>
    obtain ⟨rfl, h⟩ := h
    simpa [Post.Trail, src, dst] using ih h

def hop (x : Post p n E) : Hop p n E L := ⟨a.post x, i, a.rate⟩

end Move

structure Load (p : Nat.Primes) (n : ℕ) (E σ : Type) where
  key : σ → Post p n E
  tails : Tails p n E

namespace Load
variable (x : Load p n E σ)

structure Legal (W : World) : Prop where
  key i : (x.key i).Good W.P
  tails : x.tails.Legal W

structure Bare : Prop where
  key i : (x.key i).Good 0
  tails : x.tails = Tails.blank

def Align (y : Load p n E σ) := ∀ i, (x.key i).step = (y.key i).step

structure Link (W : World) (r : ℝ) (x y : Load p n E σ) : Prop where
  key i : Post.Link r (x.key i) (y.key i)
  tails : Tails.Link W r x.tails y.tails

structure Lit (X : Sheet p) (x : X.Pt → Load p n E σ) : Prop where
  key i : Post.Lit X (fun z => (x z).key i)
  tails : Tails.Lit X (fun z => (x z).tails)

def value (i : σ) := (x.key i).volt

end Load

structure Route (p : Nat.Primes) (n : ℕ) (E σ : Type) where
  cmds : List (Move p n E × σ)
  ender : Move p n E

namespace Route

variable (R : Route p n E σ) (x : Load p n E σ) (i : L)

def path :=
  R.cmds.map (fun c => c.1.post (x.key c.2)) ++
    (x.tails.spur ++ x.tails.app).map R.ender.post

def Walk (u v) := Post.Trail u (R.path x) v

def rate := tally R.cmds (fun c => c.1.rate)

def ask (φ : σ → ℝ) := tally R.cmds (fun c => c.1.rate * φ c.2)

def size := R.cmds.length

def nil : Route p n E σ := ⟨[], Move.stay⟩
def cons (s : σ) := {R with cmds := (.stay, s)::R.cmds}

def map (a : Move p n E) : Route p n E σ :=
  ⟨R.cmds.map (fun c => (a.comp c.1, c.2)), a.comp R.ender⟩

lemma walk_nil (u v) : nil.Walk x u v ↔ Post.Trail u (x.tails.spur ++ x.tails.app) v := by
  simp [Walk, path, nil, Move.stay]

lemma walk_cons (s u v) : (R.cons s).Walk x u v ↔
    u = (x.key s).src ∧ R.Walk x (x.key s).dst v := Iff.rfl

variable {R x}

lemma Walk.map {u v} (h : R.Walk x u v) (a : Move p n E) :
    (R.map a).Walk x (a.lat u) (a.lat v) := by
  unfold Walk path at *
  simpa [Route.map, Move.comp, Function.comp_def] using a.trail h

lemma Walk.ender {u v} (h : R.Walk x u v) (e : x.tails = Tails.blank) (a : Move p n E) :
    ({R with ender := a} : Route p n E σ).Walk x u v := by
  simpa [Walk, path, e, Tails.blank] using h

variable (R) (s : σ) (a : Move p n E) (φ : σ → ℝ)

lemma rate_map : (R.map a).rate = a.rate * R.rate := by
  simp [rate, map, tally.map, Move.comp, tally.mul]

lemma rate_cons : (R.cons s).rate = 1 + R.rate := by simp [rate, cons, Move.stay]

lemma ask_map : (R.map a).ask φ = a.rate * R.ask φ := by
  simp [ask, map, tally.map, Move.comp, mul_assoc, tally.mul]

lemma ask_cons : (R.cons s).ask φ = φ s + R.ask φ := by
  simp [ask, cons, Move.stay]

lemma ask_sub (ψ) : R.ask (φ - ψ) = R.ask φ - R.ask ψ := by simp [ask, mul_sub, tally.sub]

lemma size_map : (R.map a).size = R.size := by simp [size, map]
lemma size_cons : (R.cons s).size = R.size + 1 := rfl

end Route

structure Code (p : Nat.Primes) (n : ℕ) (E σ L : Type) where
  lane : L → Route p n E σ
  order : List L

namespace Code

variable (C : Code p n E σ L) (x : Load p n E σ)

structure License (F : Fuel) (N : ℕ) : Prop where
  nodup : C.order.Nodup
  full : ∀ i, i ∈ C.order
  size : 2 * ((C.order.map (fun i => (C.lane i).size)).sum + 2 * (C.order.length * N)) ≤ F.k
  rate : tally C.order (fun i => (C.lane i).rate) ≤ F.core
  slow : N * tally C.order (fun i => (C.lane i).ender.rate) ≤ F.slow

def ask (φ : σ → ℝ) := tally C.order (fun i => (C.lane i).ask φ)

def core (i) :=
  (C.lane i).cmds.map fun c => c.1.hop i (x.key c.2)

def slow (l) :=
  C.order.flatMap (fun i => List.map ((C.lane i).ender.hop i) l)

def plan : Plan p n E L where
  core := C.order.flatMap (C.core x)
  spur := C.slow x.tails.spur
  app := C.slow x.tails.app
  cost := x.tails.cost

def Walk (u v : Places p n E L) := ∀ i, (C.lane i).Walk x (u i) (v i)

lemma ask_sub (φ ψ) : C.ask (φ - ψ) = C.ask φ - C.ask ψ := by
  simp [ask, Route.ask_sub, tally.sub]

private lemma flat_tally {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    tally (l.flatMap f) g = tally l (fun i => tally (f i) g) := by
  induction l <;> simp_all

variable {x}

lemma score (hx : x.Legal W) : (C.plan x).score = C.ask x.value := by
  simp only [plan, Plan.score, flat_tally, core, tally.map, ask, Route.ask]
  refine tally.congr fun i _ => tally.congr fun c _ => c.1.volt (hx.key c.2)

lemma pack_slow (lic : C.License F W.N) {l : List (Post p n E)}
    (h : ∀ a ∈ l, a.Good b) (len : l.length ≤ W.N) :
    Hop.Pack (C.slow l) b F.slow := by
  constructor
  · intro y hy
    simp [slow] at hy
    obtain ⟨i, -, a, ha, rfl⟩ := hy
    exact ⟨(C.lane i).ender.nn, (C.lane i).ender.good (h a ha)⟩
  · simp only [slow, flat_tally, tally.map, Move.hop, tally.const, tally.mul]
    refine le_trans ?_ lic.slow
    apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len)
    exact tally.nonneg fun i _ => (C.lane i).ender.nn

lemma slow_length (l) : (C.slow l).length = C.order.length * l.length := by
  simp only [slow, List.length_flatMap, List.length_map]
  induction C.order with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

lemma legal (lic : C.License F W.N) (h : W.Ok) (hx : x.Legal W) :
    (C.plan x).Legal W F where
  cost := hx.tails.cost
  spur := C.pack_slow lic hx.tails.spur hx.tails.one
  app := C.pack_slow lic hx.tails.app hx.tails.two
  count := by
    simp only [Plan.hops, plan, List.length_append, List.length_flatMap, slow_length,
      core, List.length_map]
    refine le_trans ?_ lic.size
    have h1 := Nat.mul_le_mul_left C.order.length hx.tails.one
    have h2 := Nat.mul_le_mul_left C.order.length hx.tails.two
    unfold Route.size
    omega
  core := by
    constructor
    · intro y hy
      simp only [plan, core, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨i, -, c, -, rfl⟩ := hy
      exact ⟨c.1.nn, c.1.good ((hx.key _).mono h.P.2)⟩
    · simp only [plan, flat_tally, core, tally.map]
      exact lic.rate

lemma slow_nil : C.slow [] = [] := by simp [slow]

lemma bare (hx : x.Bare) : (C.plan x).Bare where
  core := by
    intro y hy
    simp only [plan, core, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨i, -, c, -, rfl⟩ := hy
    simp [Move.hop, Hop.volt, c.1.volt (hx.key _), (hx.key _).zero]
  spur := by simp [plan, hx.tails, Tails.blank, slow_nil]
  app := by simp [plan, hx.tails, Tails.blank, slow_nil]

variable {α β D : Type} {y : Load p n E σ}

private lemma flat₂ (l : List α) {f g : α → List β} {P : β → β → Prop}
    (h : ∀ i, List.Forall₂ P (f i) (g i)) :
    List.Forall₂ P (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons i _ ih =>
    simp only [List.flatMap_cons]
    have w := h i
    generalize f i = u, g i = v at *
    induction w with
    | nil => exact ih
    | cons a _ ih2 => exact .cons a ih2

private lemma map₂ (l : List α) {f g : α → β} {P : β → β → Prop}
    (h : ∀ i, P (f i) (g i)) :
    List.Forall₂ P (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons i _ ih => exact .cons (h i) ih

lemma key (h : x.Align y) : (C.plan x).Key (C.plan y) := by
  simp only [plan, Plan.Key]
  exact flat₂ _ fun i => map₂ _ fun c => ⟨rfl, c.1.key (h _)⟩

lemma slow_link {l k} (h : List.Forall₂ (Post.Link r) l k) :
    List.Forall₂ (Hop.Link r) (C.slow l) (C.slow k) := by
  apply flat₂
  intro i
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨rfl, rfl, (C.lane i).ender.link a⟩ ih

lemma link (h : Load.Link W r x y) : Plan.Link W r (C.plan x) (C.plan y) where
  core := by
    simp only [plan]
    exact flat₂ _ fun i => map₂ _ fun c => ⟨rfl, rfl, c.1.link (h.key _)⟩
  spur := by
    rcases h.tails.spur with ⟨e, t⟩|a
    · exact .inl ⟨e, by simp [plan, t, slow_nil]⟩
    · exact .inr (C.slow_link a)
  app := by simp [plan, h.tails.app, slow_nil]
  cost := h.tails.cost

private lemma flat_tape (l : List α) {f : D → α → List β} {P : (D → β) → Prop}
    (h : ∀ i, Tape P fun z => f z i) :
    Tape P fun z => l.flatMap (f z) := by
  induction l with
  | nil => exact Tape.nil
  | cons i _ ih => exact (h i).append ih

private lemma map_tape (l : List α) {f : D → α → β} {P : (D → β) → Prop}
    (h : ∀ i, P fun z => f z i) :
    Tape P fun z => l.map (f z) := by
  induction l with
  | nil => exact Tape.nil
  | cons i _ ih => exact Tape.cons (h i) ih

lemma slow_lit {l} (h : Tape (Post.Lit X) l) :
    Tape (Hop.Lit X) fun z => C.slow (l z) :=
  flat_tape _ fun i => h.map _ fun _ a => ⟨fun _ _ => rfl, fun _ _ => rfl, (C.lane i).ender.lit a⟩

lemma lit {x} (h : Load.Lit X x) : Plan.Lit X fun z => C.plan (x z) where
  spur := C.slow_lit h.tails.spur
  app := C.slow_lit h.tails.app
  cost := h.tails.cost
  core := by
    simp only [plan]
    exact flat_tape _ fun i => map_tape _ fun c =>
      ⟨fun _ _ => rfl, fun _ _ => rfl, c.1.lit (h.key _)⟩

open Classical in
private lemma row (i : L) (f : L → List (Hop p n E L)) (g : List (Post p n E))
    (hf : ∀ j, Hop.row i (f j) = if i = j then g else [])
    {l : List L} (h : l.Nodup) : Hop.row i (l.flatMap f) =
      if i ∈ l then g else [] := by
  induction l with
  | nil => simp [Hop.row]
  | cons j l ih =>
    obtain ⟨hj, h⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, Hop.row, List.filterMap_append, ← Hop.row, ← Hop.row, hf, ih h]
    by_cases hi : i = j
    · subst j; simp [hj]
    · simp [hi]

open Classical in
private lemma atLane (lic : C.License F W.N) (i : L)
    (l : L → List α) (k : L → α → Post p n E) (w : L → α → ℝ) :
    Hop.row i (C.order.flatMap (fun j => (l j).map (fun a => ⟨k j a, j, w j a⟩))) =
      (l i).map (k i) := by
  rw [row i _ ((l i).map (k i)) _ lic.nodup, ite_eq_left (lic.full i)]
  intro j
  by_cases h : i = j <;> simp [Hop.row, h]

lemma route (lic : C.License F W.N) {u v} (h : C.Walk x u v) :
    Hop.Route u (C.plan x).hops v := by
  intro i
  have u₁ : Hop.row i (C.plan x).core =
      (C.lane i).cmds.map (fun c => c.1.post (x.key c.2)) :=
    C.atLane lic i (fun j => (C.lane j).cmds)
      (fun _ c => c.1.post (x.key c.2)) (fun _ c => c.1.rate)
  have u₂ l : Hop.row i (C.slow l) = l.map (C.lane i).ender.post :=
    C.atLane lic i (fun _ => l) (fun j => (C.lane j).ender.post)
      (fun j _ => (C.lane j).ender.rate)
  have cat (l k : List (Hop p n E L)) : Hop.row i (l ++ k) = Hop.row i l ++ Hop.row i k :=
    List.filterMap_append
  rw [Plan.hops, cat, cat, u₁]
  simp only [plan, u₂, List.append_assoc, ← List.map_append]
  exact h i

end Code

end OAI.NumberTheory.Langlands.LatticeModifications.Gale

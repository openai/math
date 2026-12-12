module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.HodgeVariation
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireProducts

/-!
# BlockStates

A song is a geodesic tree whose terminals are themselves *pairs* of
gate scripts, to be interpreted by midpoints. In the construction,
pair-valued terminals are useful in order to keep the leaf (terminal)
construction, "one midpoint", intact through tensor products.

References and credits as in `Syntax`, `Rope`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Filter

variable {ι : Type} {G : Reg ι → Type*} {X Y : Reg ι}

/-- Non-geodesic syntax, for a sharper common input result. -/
@[simp] def Seed.Plain : {X : Reg ι} → Seed G X → Prop
  | _, .O .. => True
  | _, .ghz .. => True
  | _, .flag .. => True
  | _, .tensor x y => x.Plain ∧ y.Plain
  | _, .seg .. => False
  | _, .perm _ x => x.Plain
  | _, .gate _ x => x.Plain

@[simp] lemma Seed.plain_clamp (x : Seed G X) (B : ℝ) :
    (x.clamp B).Plain ↔ x.Plain := by
  induction x <;> simp [clamp, *]

/-- BlockStates. -/
abbrev EvaluationDiagram (G : Reg ι → Type*) (X : Reg ι) :=
  Rope ι (Bool → Script G X)

/-- Complexity and permitted gates. -/
structure EvaluationDiagram.Tab (n : ℕ) (l : List (Σ X, G X)) (x : EvaluationDiagram G X) : Prop where
  depth : x.depth ≤ n
  pay : x.All fun a => ∀ i, (a i).depth ≤ n ∧ (a i).gates ⊆ l

namespace EvaluationDiagram

open scoped unitInterval

variable {x : EvaluationDiagram G X} {y : EvaluationDiagram G Y} {n m : ℕ} {l l' : List (Σ X, G X)}

lemma Tab.mono (h : Tab n l x) (a : n ≤ m) : Tab m l x :=
  ⟨h.depth.trans a, h.pay.imp fun _ hx i => ⟨(hx i).1.trans a, (hx i).2⟩⟩

lemma Tab.weaken (h : Tab n l x) (b : l ⊆ l') : Tab n l' x :=
  ⟨h.depth, h.pay.imp fun _ hx i => ⟨(hx i).1, fun _ h => b ((hx i).2 h)⟩⟩

lemma Tab.seg (h : Tab n l x) {z : EvaluationDiagram G X} (k : Tab n l z) (u : ι → I) :
    Tab (n+1) l (.seg u x z) :=
  ⟨Nat.add_le_add_right (max_le h.depth k.depth) _,
    (h.mono (Nat.le_succ _)).pay, (k.mono (Nat.le_succ _)).pay⟩

def stay (X : Reg ι) : EvaluationDiagram G X := .leaf fun _ => .ident _

@[simp] lemma depth_stay : (stay X : EvaluationDiagram G X).depth = 0 := rfl

lemma Tab.stay : Tab 0 l (stay X) := ⟨le_rfl, fun _ => by simp⟩

def act (x : EvaluationDiagram G X) (s : Script G X) : EvaluationDiagram G X :=
  x.map fun a i => (a i).seq s

@[simp] lemma depth_act (s : Script G X) : (x.act s).depth = x.depth :=
  Rope.depth_map ..

lemma Tab.act (h : Tab n l x) {s : Script G X}
    (hs : s.depth ≤ n) (hg : s.gates ⊆ l) :
    Tab (n+1) l (x.act s) where
  depth := by rw [depth_act]; exact Nat.le_succ_of_le h.depth
  pay := (Rope.all_map ..).mpr (h.pay.imp fun _ hx i =>
    ⟨Nat.succ_le_succ (max_le (hx i).1 hs), by
      rw [Script.gates, List.append_subset]
      exact ⟨(hx i).2, hg⟩⟩)

def pair (x : EvaluationDiagram G X) (y : EvaluationDiagram G Y) : EvaluationDiagram G (X.prod Y) :=
  x.bi (fun a b i => .tensor (a i) (b i)) y

@[simp] lemma depth_pair : (x.pair y).depth = x.depth + y.depth := Rope.depth_bi ..

lemma Tab.pair (h : Tab n l x) (k : Tab m l y) :
    Tab (n+m+1) l (x.pair y) where
  depth := by rw [depth_pair]; exact Nat.le_succ_of_le (Nat.add_le_add h.depth k.depth)
  pay := (Rope.all_bi ..).mpr (h.pay.imp fun _ hx => k.pay.imp fun _ hy i =>
    ⟨Nat.succ_le_succ (max_le (Nat.le_add_right_of_le (hx i).1)
        (Nat.le_add_left_of_le (hy i).1)), by
      rw [Script.gates, List.append_subset]
      exact ⟨(hx i).2, (hy i).2⟩⟩)

lemma Tab.spin (h : Tab n l x) (e : ∀ i, X i ≃ X i) :
    Tab (n+1) l (x.act (.perm e)) := h.act (by simp) (by simp)

def transport (e : ∀ i, X i ≃ Y i) (x : EvaluationDiagram G X) : EvaluationDiagram G Y :=
  x.map fun a i => .reindex e (a i)

@[simp] lemma depth_transport (e : ∀ i, X i ≃ Y i) :
    (x.transport e).depth = x.depth := Rope.depth_map ..

lemma Tab.transport (h : Tab n l x) (e : ∀ i, X i ≃ Y i) :
    Tab (n+1) l (x.transport e) where
  depth := by rw [depth_transport]; exact Nat.le_succ_of_le h.depth
  pay := (Rope.all_map ..).mpr (h.pay.imp fun _ hx i =>
    ⟨Nat.succ_le_succ (hx i).1, (hx i).2⟩)

def expand (x : EvaluationDiagram G X) : Rope ι (Script G X) :=
  x.bind fun a => .seg (fun _ => halfTime) (.leaf (a false)) (.leaf (a true))

lemma depth_expand : x.expand.depth = x.depth + 1 :=
  Rope.depth_bind (.of_true fun _ => rfl)

lemma Tab.expand (h : Tab n l x) :
    x.expand.All fun a => a.depth ≤ n ∧ a.gates ⊆ l :=
  (Rope.all_bind ..).mpr (h.pay.imp fun _ hx => ⟨hx _, hx _⟩)

end EvaluationDiagram

/-- Parameters for format estimates (fixed through a common input construction). -/
structure EvaluationScale (ι : Type) where
  k : ℝ
  R : ℝ
  hk : 0 < k
  hR : 0 < R
  L : ℕ
  step : ι → ℝ
  ℓ : Filter ι

namespace EvaluationScale

abbrev crew (d : EvaluationScale ι) (n : ℕ) := Crew d.step d.ℓ d.k d.R n

structure Stage (d : EvaluationScale ι) (n : ℕ) (b : Cable X) : Prop where
  crew : d.crew n X
  format : b.Format d.L (n * d.k)
  depth : b.depth ≤ n

variable {d : EvaluationScale ι} {n m : ℕ} {b : Cable X}

lemma crew.more (h : d.crew n X) (l : n ≤ m) : d.crew m X :=
  h.mono (by exact_mod_cast l)

lemma crew.pair (h : d.crew n X) (k : d.crew m Y) :
    d.crew (n+m) (X.prod Y) := by
  unfold EvaluationScale.crew
  rw [Nat.cast_add]
  exact h.prod k

lemma Stage.mono (h : d.Stage n b) (l : n ≤ m) : d.Stage m b :=
  ⟨h.crew.more l, h.format.mono (mul_le_mul_of_nonneg_right
    (by exact_mod_cast l) d.hk.le), h.depth.trans l⟩

lemma Stage.O (h : d.crew n X) : d.Stage n (.O X) := ⟨h, trivial, Nat.zero_le _⟩

lemma Stage.perm (h : d.Stage n b) (e : ∀ i, X i ≃ Y i) :
    d.Stage (n+1) (b.perm e) :=
  let h' := h.mono (Nat.le_succ _)
  ⟨h'.crew.perm e, h'.format, Nat.succ_le_succ h.depth⟩

lemma Stage.tensor (h : d.Stage n b) {c : Cable Y} (k : d.Stage m c) :
    d.Stage (n+m+1) (b.tensor c) :=
  ⟨(h.crew.pair k.crew).more (Nat.le_succ _),
    ⟨(h.mono (by omega)).format, (k.mono (by omega)).format⟩,
    Nat.succ_le_succ (max_le (Nat.le_add_right_of_le h.depth) (Nat.le_add_left_of_le k.depth))⟩

end EvaluationScale

end OAI.NumberTheory.Transcendence.VolumeComparison

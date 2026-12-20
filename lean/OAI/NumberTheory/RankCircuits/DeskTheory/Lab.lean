module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.DeskTheory.Tuple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

/-!
An anchored tape is a multiset of probes (queries) addressed to signals
all available in a configuration at an anchor. A lab prices such pairs of
valid configuration and tape. This file isolates just the structure needed
to obtain an exact flow price. We handle the probe-world semantics separately.
-/

structure Query (P : Ports) (α : Type) where
  d : ℝ
  l : P.Label
  f : α → P.Val l

abbrev Tape (P : Ports) (α : Type) := Multiset (Query P α)

namespace Tape

def pull (g : β → α) : Tape P α →+ Tape P β where
  toFun := Multiset.map (fun q => ⟨q.d,q.l,q.f ∘ g⟩)
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add _ _ _

def prod (w : Tape P α) (u : Tape P β) : Tape P (α × β) :=
  pull Prod.fst w + pull Prod.snd u

abbrev read (d : ℝ) (l : P.Label) (f : α → P.Val l) : Tape P α := {⟨d,l,f⟩}

inductive Mix (s : ℝ) : Tape P α → Tape P α → Tape P α → Prop where
  | refl (w) : Mix s w w w
  | add {w₁ w₂ w₃ u₁ u₂ u₃} :
      Mix s w₁ w₂ w₃ → Mix s u₁ u₂ u₃ → Mix s (w₁+u₁) (w₂+u₂) (w₃+u₃)
  | read (d e : ℝ) (l : P.Label) (f : α → P.Val l) :
      Mix s (read d l f) (read e l f) (read ((1-s)*d+s*e) l f)

lemma pull_mem (w : Tape P α) (g : β → α) (q : Query P β) :
    q ∈ pull g w ↔ ∃ t ∈ w, (⟨t.d,t.l,t.f ∘ g⟩ : Query P β) = q :=
  Multiset.mem_map

lemma pull_read (g : β → α) (d l f) :
    pull g (read (P := P) d l f) = read d l (f ∘ g) := rfl

lemma pull_pull {w : Tape P α} (f : β → α) (g : Ω → β) :
    pull g (pull f w) = pull (f ∘ g) w :=
  Multiset.map_map _ _ _

lemma Mix.pull {s} {w₁ w₂ w₃ : Tape P α} (h : Mix s w₁ w₂ w₃) (g : β → α) :
    Mix s (pull g w₁) (pull g w₂) (pull g w₃) := by
  induction h with
  | refl => exact .refl _
  | add _ _ a b => simpa using a.add b
  | read d e l f => exact .read d e l (f ∘ g)

end Tape

structure Legit (h : ℝ) (x : Config S K α) (w : Tape P α) : Prop where
  valid : x.Valid
  held : ∀ q ∈ w, x.Holds (S.core h) q.f

/-- Assign prices to anchored tapes. -/
structure Lab (C : Costs S K) (v : Flavor K) (P : Ports) where
  cost {α : Type} [Finite α] [Nonempty α] :
    ℝ → Config S K α → Tape P α → ℝ
  base {α : Type} [Finite α] [Nonempty α] (h) {x : Config S K α} (hx : x.Valid) :
    cost h x 0 = C.cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {y : Config S K β} {u} (hy : Legit h y u) :
    cost h (x.prod y) (w.prod u) = cost h x w + cost h y u
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : Config S K α} {w} (hx : Legit h x w) (e : β ≃ α) :
    cost h (Config.pull e x) (Tape.pull e w) = cost h x w
  mono {α : Type} [Finite α] [Nonempty α]
    {h} {x y : Config S K α} {w u} (hx : Legit h x w) (hy : Legit h (x+y) (w+u)) :
    cost h x w ≤ cost h (x+y) (w+u)
  free {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {p : S.Site} {A : Type} {f : α → A} (hp : x.Holds p f) :
    cost h (x + record p f) w = cost h x w
  convex {α : Type} [Finite α] [Nonempty α]
    {h} {x y z : Config S K α} {w u r}
    (hx : Legit h x w) (hy : Legit h y u) (hz : Legit h z r)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (mix : Mix s x y z) (tm : Tape.Mix s w u r) :
    cost h z r ≤ (1-s)*cost h x w + s*cost h y u
  anchor {α : Type} [Finite α] [Nonempty α]
    {h k} {x : Config S K α} {w} (hx : Legit h x w) (hy : Legit k x w) :
    cost h x w = cost k x w
  exact {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {d : ℝ} {l : P.Label} {f : α → P.Val l}
    (ha : x.Holds (S.core h) f) (hd : x.Holds (S.core d) f) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  shallow {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {d e : ℝ} {l : P.Label} {f : α → P.Val l}
    (hf : (⟨e,l,f⟩ : Query P α) ∈ w) (hde : d ≤ e) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  diff {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {d : ℝ} {l : P.Label} {f g : α → P.Val l}
    (hf : (⟨d,l,f⟩ : Query P α) ∈ w) (hg : (⟨d,l,g⟩ : Query P α) ∈ w) :
    cost h x (w + Tape.read d l (f-g)) ≤ cost h x w

namespace Legit
omit [NumberField K]
variable {h : ℝ} {x y : Config S K α} {w u : Tape P α}

lemma add_cfg (a : Legit h x w) (hy : y.Good) : Legit h (x+y) w :=
  ⟨a.valid.add hy, fun q hq => (a.held q hq).add⟩

lemma left (a : Legit h x (w+u)) : Legit h x w :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inl hq))⟩

lemma right (a : Legit h x (w+u)) : Legit h x u :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inr hq))⟩

end Legit

namespace Lab
variable [Finite α] [Nonempty α] {h : ℝ} {x y : Config S K α} {w u : Tape P α}
  (L : Lab C v P)

lemma mono_cfg (hx : Legit h x w) (hy : y.Good) :
    L.cost h x w ≤ L.cost h (x+y) w := by
  simpa using L.mono hx (y := y) (u := 0) (by simpa using hx.add_cfg hy)

lemma mono_tape (hx : Legit h x (w+u)) : L.cost h x w ≤ L.cost h x (w+u) := by
  simpa using L.mono hx.left (y := 0) (u := u) (by simpa using hx)

lemma chord (h : ℝ) (w : Tape P α) :
    ChordCompatible (fun x => Legit h x w) (fun x => L.cost h x w) where
  valid := Legit.add_cfg
  mono := L.mono_cfg
  free hx hp := L.free hx hp
  convex x y z s m := L.convex x y z s m (.refl _)

lemma same (hx : Legit h x w) (hy : Legit h y w) (m : Match x y) :
    L.cost h x w = L.cost h y w :=
  m.eq_of (L.chord h w) hx hy

end Lab

/-- The empty-probe lab. -/
def simpleLab (C : Costs S K) (v : Flavor K) : Lab C v plain where
  cost _ x _ := C.cost v x
  base _ _ _ := rfl
  prod hx _ _ hy := C.prod v hx.valid hy.valid
  pull hx e := C.pull v hx.valid e
  mono hx hy := C.mono v hx.valid (good_add.mp hy.valid.good).2
  free hx _ _ _ hp := C.free v hx.valid hp
  convex hx hy _ _ hs m _ := C.convex v hx.valid hy.valid hs m
  anchor _ _ := rfl
  exact _ _ _ _ _ _ := le_rfl
  shallow _ _ _ _ _ _ _ := le_rfl
  diff _ _ _ _ _ _ _ := le_rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spread
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Contact

/-!
# Families of similar problems

On each scene we work with a family, a collection of local problems
at each point. For validity we require similarity, and only a mild
coherence condition: at every point, some problem of the family
extends in a neighborhood. This makes it easy to enlarge families
when passing to auxiliary problems.

Similarity will ensure the centers we choose only depend on the
family and not on the particular local member used to construct them.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

abbrev Sys (X : Scene k) (m : ℕ+) := ∀ x, Problem (X.place x) m

structure RegularSys (x : X.X) (p : Sys X m) : Prop where
  space : Spread x (fun y => (p y).H)
  ideal : Spread x (fun y => (p y).I)

structure Family (X : Scene k) (m : ℕ+) where
  has : ∀ x, Problem (X.place x) m → Prop

namespace Family

variable (L : Family X m)

def Nearby (x : X.X) (p : Sys X m) : Prop := ∀ᶠ y in 𝓝 x, L.has y (p y)

structure Valid (F : Finset ℕ) (c : ℕ) : Prop where
  labels : F ⊆ X.labels
  fit : ∀ {x p}, L.has x p → Fits (X.border x) F p.H c
  similar : ∀ {x p q}, L.has x p → L.has x q → Similar (X.border x) p q
  localize : ∀ x, ∃ p, L.Nearby x p ∧ RegularSys x p

def after (s : Step X Y) : Family Y m where
  has y p' := ∃ p, L.has (s.f y) p ∧ p.turn (s.move y) = p'

def Done (gentle : Prop) : Prop :=
  ∀ x p, L.has x p → ¬ p.Bad (X.border x) gentle

def Allows (gentle : Prop) (s : Step X Y) : Prop :=
  ∀ x p, L.has x p → p.Permitted (X.border x) gentle (s.C.stalk x)

/-- A finite sequence of allowed steps ending in a good family exists. -/
inductive Solved (gentle : Prop) : {X : Scene k} → Family X m → Prop
  | finish {X : Scene k} {L : Family X m} (h : L.Done gentle) : Solved gentle L
  | step {X Y : Scene k} {L : Family X m} (s : Step X Y)
      (ok : L.Allows gentle s) (rest : Solved gentle (L.after s)) : Solved gentle L

variable {L}

lemma Nearby.here {p : Sys X m} (h : L.Nearby x p) : L.has x (p x) :=
  Eventually.self_of_nhds (p := fun y => L.has y (p y)) h

lemma Valid.member (h : L.Valid F c) (x : X.X) : ∃ p, L.has x p :=
  let ⟨_,hn,_⟩ := h.localize x
  ⟨_,hn.here⟩

lemma Allows.accept {s : Step X Y} (ok : L.Allows gentle s) {y : Y.X} {p}
    (hp : L.has (s.f y) p) : p.Accept (s.move y).C :=
  (ok _ p hp).accept

lemma Valid.after (v : L.Valid F c) {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Valid F c where
  labels := v.labels.trans s.labels
  fit := by
    rintro y _ ⟨p,hp,rfl⟩
    exact Problem.fit_turn (v.fit hp) (s.cross y) (ok.accept hp)
  similar := by
    rintro y _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (v.similar hp hq).turn (s.cross y) (ok.accept hp)
  localize y := by
    obtain ⟨p,hp,h⟩ := v.localize (s.f y)
    have he : Spread y (fun z => (s.move z).E) :=
      Spread.pull s y (Spread.stalk s.C)
    have hh : Spread y (fun z => (s.move z).strict (p (s.f z)).H) :=
      (Spread.pull s y h.space).quot he
    refine ⟨fun z => (p (s.f z)).turn (s.move z), ?_,
      hh, (hh.sup (Spread.pull s y h.ideal)).quot (he.pow m)⟩
    exact ((s.f.continuous.tendsto y).eventually hp).mono fun z hz => ⟨_,hz,rfl⟩

/-- Glue local center ideals defined using any member of the family. -/
lemma Valid.step (v : L.Valid F c)
    (J : ∀ x, Problem (X.place x) m → Ideal (X.place x).A) (A : Finset ℕ)
    (intrinsic : ∀ x p q, L.has x p → L.has x q → J x p = J x q)
    (spread : ∀ x (p : Sys X m), L.has x (p x) → RegularSys x p →
      Spread x (fun y => J y (p y)))
    (perm : ∀ x p, L.has x p → (X.border x).Center A (J x p) ∧
      p.Permitted (X.border x) gentle (J x p)) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = A ∧
      ∀ y p, L.has (s.f y) p → J (s.f y) p = (s.move y).C := by
  choose p hp using v.member
  have h (x) : QCAt x (fun y => J y (p y)) := by
    obtain ⟨q,hq,hr⟩ := v.localize x
    exact ((spread x q hq.here hr).congr
      (Eventually.mono hq fun y hy => intrinsic y _ _ hy (hp y))).fgAt.qcAt
  have hc : X.Center A (ofStalk _ h) := by
    intro x
    erw [stalk_ofStalk]
    exact (perm x _ (hp x)).1
  obtain ⟨Y,s,a,c⟩ := hc.step
  have e (x q) (hq : L.has x q) : J x q = s.C.stalk x := by
    erw [c, stalk_ofStalk]; exact intrinsic x _ _ hq (hp x)
  exact ⟨Y,s,fun x q hq => e x q hq ▸ (perm x q hq).2, a, fun y => e _⟩

/-- The induction hypothesis for solving problems: d bounds
dimension and c is the subspace codimension. -/
def Goal (k : Type) [Field k] [CharZero k] (d c : ℕ) : Prop :=
  ∀ {X : Scene k} {m : ℕ+} {F : Finset ℕ} {L : Family X m} {gentle : Prop},
    X.DimLE d → L.Valid F c → (gentle → m = 1) → L.Solved gentle

end Family

end OAI.NumberTheory.Transcendence.Resolution

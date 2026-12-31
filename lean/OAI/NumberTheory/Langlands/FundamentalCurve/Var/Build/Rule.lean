module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Tile


/-!
# Graph rules on tiled strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {t : VTape R G}

/-- A row on a board tick: array of tiles, only indices < count used.
Total function for easy positional transport. -/
structure Slat (D : Deck t) (x : Ctx R.Bundle) where
  count : ℕ
  at_ : ℕ → Tile D x

def Slat.map {D : Deck t} (s : Slat D x) (e : x.Emb y) : Slat D y :=
  ⟨s.count, fun i ↦ (s.at_ i).map e⟩

open VTape
variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

class Ready (t : VTape R G) : Prop where
  valid : t.Valid

variable {I : Type}

/-- An expression for a clear raw cut using row variables.
Evaluates on arbitrary arrays, uniformly in positional context. -/
structure Rule [Ready t] (d : I → Deck t) (ι : Type) where
  run (i) {x : Ctx R.Bundle} : (ι → Slat (d i) x) → x.space.Cut
  natural (i) {x y : Ctx R.Bundle} (s) (e : x.Emb y) :
    cyl[e] (run i s) = run i (fun j ↦ (s j).map e)
  clear (i) {x : Ctx R.Bundle} (s) : x.Neutral → x.space.Clear (run i s)

namespace Rule
variable [Ready t] {ι κ ν : Type} {d : I → Deck t}

theorem ext {r s : Rule d ι} (h : ∀ i {x : Ctx R.Bundle} (a : ι → Slat (d i) x),
    r.run i a = s.run i a) : r = s := by
  cases r; cases s
  congr
  funext i x a
  exact h i a

instance : SemilatticeInf (Rule d ι) where
  le r s := ∀ i {x : Ctx R.Bundle} (a : ι → Slat (d i) x), r.run i a ≤ s.run i a
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h g i _ a := (h i a).trans (g i a)
  le_antisymm _ _ h g := ext fun i _ a ↦ (h i a).antisymm (g i a)
  inf r s :=
    { run := fun i _ a ↦ r.run i a ⊓ s.run i a
      natural := by intros; rw [insertA_inf, r.natural, s.natural]
      clear := fun i _ a hx ↦ (Ready.valid (t := t)).clear_inf hx.space
        (r.clear i a hx) (s.clear i a hx) }
  inf_le_left _ _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ _ := inf_le_right
  le_inf _ _ _ h g i _ a := le_inf (h i a) (g i a)

instance : OrderTop (Rule d ι) where
  top := ⟨fun _ _ _ ↦ ⊤, by intros; simp, fun _ _ _ hx ↦
    (Ready.valid (t := t)).clear_top hx.space⟩
  le_top _ _ _ _ := le_top

def relabel (f : ι → κ) (r : Rule d ι) : Rule d κ where
  run i _ a := r.run i (fun j ↦ a (f j))
  clear i _ _ := r.clear i _
  natural i _ _ _ := r.natural i _

variable (r s : Rule d ι)

@[simp] lemma relabel_relabel (f : ι → κ) (g : κ → ν) :
    (r.relabel f).relabel g = r.relabel (fun i ↦ g (f i)) := rfl
@[simp] lemma relabel_inf (f : ι → κ) :
    (r ⊓ s).relabel f = r.relabel f ⊓ s.relabel f := rfl
@[simp] lemma relabel_top (f : ι → κ) :
    (⊤ : Rule d ι).relabel f = ⊤ := rfl

@[simp] lemma relabel_infs (f : ι → κ) (s : Finset ν) (p : ν → Rule d ι) :
    (s.inf p).relabel f = s.inf (fun j ↦ (p j).relabel f) := by
  classical
  induction s using Finset.induction <;> simp [*]

variable (i : I) (a : ι → Slat (d i) x)

@[simp] lemma run_inf : (r ⊓ s).run i a = r.run i a ⊓ s.run i a := rfl
@[simp] lemma run_top : (⊤ : Rule d ι).run i a = ⊤ := rfl
@[simp] lemma run_infs (s : Finset ν) (p : ν → Rule d ι) :
    (s.inf p).run i a = s.inf (fun j ↦ (p j).run i a) := by
  classical
  induction s using Finset.induction <;> simp [*]

open Finset

/-- One row edge. -/
def cable (j k : ι) (P : I → LProfile G) : Rule d ι where
  run i _ a := (range (a j).count).inf fun u ↦ (range (a k).count).inf fun v ↦
    t.edge ((a j).at_ u).seat ((a k).at_ v).seat (P i)
  natural i _ _ a e := by
    simp only [insertA_finset_inf, insert_edge]
    rfl
  clear i _ a hx :=
    have v : t.Valid := Ready.valid
    v.clear_finset_inf hx.space fun _ _ ↦
      v.clear_finset_inf hx.space fun _ _ ↦ v.clear_edge _ _ _ hx

variable (j k : ι) (P : I → LProfile G)

@[simp] lemma relabel_cable (f : ι → κ) :
    (cable (d := d) j k P).relabel f = cable (f j) (f k) P := rfl

lemma le_run_cable (X : x.space.Cut) : X ≤ (cable j k P).run i a ↔
    ∀ u < (a j).count, ∀ v < (a k).count,
      X ≤ t.edge ((a j).at_ u).seat ((a k).at_ v).seat (P i) := by
  simp [cable, Finset.le_inf_iff]

lemma cable_zero : cable (d := d) j k (fun _ ↦ 0) = ⊤ :=
  top_unique fun _ _ _ ↦ (le_run_cable ..).mpr fun _ _ _ _ ↦
    (Ready.valid.edge_zero ..).ge

lemma cable_rev : cable (d := d) j k P = cable k j (fun i ↦ (P i).rev) := by
  apply ext
  intro i x a
  apply eq_of_forall_le_iff
  intro X
  rw [le_run_cable, le_run_cable]

  exact ⟨fun h _ g _ f ↦ (h _ f _ g).trans (Ready.valid.edge_rev ..).le,
    fun h _ g _ f ↦ (h _ f _ g).trans (Ready.valid.edge_rev ..).ge⟩

/-- Row graph. -/
def graph [Fintype ι] (P : ι → ι → I → LProfile G) : Rule d ι :=
  univ.inf fun j ↦ univ.inf fun k ↦ cable j k (P j k)

lemma le_graph [Fintype ι] (P : ι → ι → I → LProfile G) :
    r ≤ graph P ↔ ∀ j k, r ≤ cable j k (P j k) := by simp [graph, Finset.le_inf_iff]

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

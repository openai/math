module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Contrast

/-!
# Arrays at kiosks

Finite systems of maps on sheets. Tests for exactness and solvability
in a reader. Transfer and joint kernel capture criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open CategoryTheory.Langlands

open PIT
open scoped Ac

section

open bipro

variable {C : Ac} [Abel C] {J K L : Type*} [Fintype J] [Fintype K] [Fintype L]
variable {X : J → C} {Y : K → C} {Z : L → C}
variable (f : ∀ k j, Mor (X j) (Y k)) (g : ∀ l k, Mor (Y k) (Z l))

def mv (x : ∀ j, El (X j)) : ∀ k, El (Y k) :=
  fun k => ∑ j, f k j (x j)

def runs :=
  ∀ y, mv g y = 0 ↔ ∃ x, mv f x = y

def reaches (j : J) :=
  ∀ z, ∃ x, mv f x = 0 ∧ x j = z

theorem tuple_mv (x) :
    matrix f (tuple x) = tuple (mv f x) :=
  matrix_tuple _ _

theorem tuple_mv_zero (x) :
    matrix f (tuple x) = 0 ↔ mv f x = 0 := by
  rw [tuple_mv, ← tuple_zero, tuple_injective.eq_iff]
  rfl

theorem tuple_surjective : Function.Surjective (tuple (X := X)) :=
  fun y => ⟨fun j => proj X j y, el_ext (fun _ => proj_tuple ..)⟩

theorem exact_iff_runs :
    ExactA (matrix f) (matrix g) ↔ runs f g := by
  rw [ExactA, tuple_surjective.forall]
  unfold runs
  refine forall_congr' fun y => ?_
  rw [tuple_mv_zero, tuple_surjective.exists]
  simp only [tuple_mv, tuple_injective.eq_iff]

theorem block_iff_runs (p : BiproData X) (q : BiproData Y) (r : BiproData Z) :
    ExactA (p.blockMap q f) (q.blockMap r g) ↔ runs f g := by
  rw [← exact_iff_runs, ExactA.iff_range, q.blockMap_ker,
    BiproData.blockMap, p.iso.hom_epic.range_seq, Mor.range_seq,
    q.iso.inv_monic.push_injective.eq_iff, ExactA.iff_range]

theorem reaches.full {j} (h : reaches f j) :
    (proj X j).push (matrix f).ker = ⊤ := by
  refine top_unique fun z _ => ?_
  obtain ⟨x,hx,rfl⟩ := h z
  exact ⟨_, (tuple_mv_zero f x).mpr hx, proj_tuple ..⟩

end

variable {I D ι : Type} {U : UFrame I} {M : Machine I}
variable {H L : I → Heart} {e : ∀ i, (M.bench i).Eye (H i)}
variable {m : Air U H} {n : Air U L} {p : Paper M.R}
variable [Serre.Available.{0}]

structure Rail (M : Machine I) (D : Type) where
  idx : Fidx
  atp : idx → Sheet M.N D

namespace Rail

abbrev Arr (x y : Rail M D) :=
  ∀ i j, MX M (x.atp j).box (y.atp i).box

variable {x y z : Rail M D} (r : Reader M D)

def maps (f : x.Arr y) :=
  fun i j => r.map (x.atp j) (y.atp i) (f i j)

def Exact (f : x.Arr y) (g : y.Arr z) := runs (maps r f) (maps r g)

def Solves (f : x.Arr y) (j : x.idx) := reaches (maps r f) j

end Rail

namespace Kiosk

open Rail

variable (k : Kiosk D e m p) (v : Reel e m p n)

@[implicit_reducible]
def tree (x : Rail M D) : Tree e M.R := ⟨x.idx, fun j => k.vine (x.atp j)⟩

abbrev hem (x : Rail M D) := (k.tree x).hem k.store m

theorem small (x) : (k.hem x).Small := fun _ => k.tame _

abbrev line (x : Rail M D) := ((k.hem x).total k.store).strip

theorem elen_line (x) : elen m.plan.cat (k.line x).obj ≠ ⊤ :=
  (k.small x).total k.store

variable {x y z : Rail M D} (f : x.Arr y) (g : y.Arr z)

def eqs : (k.tree x).Eqs (k.tree y) :=
  fun i a b => (f a b).val i (k.mask i)

abbrev cells :=
  (k.tree x).cells k.store m _ (k.eqs f)

def Pass :=
  ∀ i j, k.License (x.atp j) (y.atp i) (f i j)

def arrows : (k.hem x).Arrow (k.hem y) := maps k.reader f

def turnsArrows :=
  (k.hem x).turnArrow (k.hem y) v (k.arrows f)

def tram : Mor (k.line x).obj (k.line y).obj :=
  ((k.hem x).sum k.store).blockMap ((k.hem y).sum k.store) (k.arrows f)

def turnsTram : Mor (v.read (k.line x)) (v.read (k.line y)) :=
  ((k.hem x).turn k.store v).blockMap ((k.hem y).turn k.store v) (k.turnsArrows v f)

theorem exact_tram_iff :
    ExactA (k.tram f) (k.tram g) ↔ Exact k.reader f g :=
  block_iff_runs (k.arrows f) (k.arrows g) _ _ _

theorem exact_turnsTram_iff :
    ExactA (k.turnsTram v f) (k.turnsTram v g) ↔ Exact (k.turns v) f g :=
  block_iff_runs (k.turnsArrows v f) (k.turnsArrows v g) _ _ _

variable {k f g}

theorem Pass.reads (hf : k.Pass f) :
    (k.hem x).Reads (k.hem y) p (k.cells f) (k.arrows f) :=
  fun i j => (hf i j).sends

theorem Pass.visible (hf : k.Pass f) :
    (k.line x).Visible p (k.line y) (k.tram f) :=
  (hf.reads.total k.store).result

theorem Pass.turns (hf : k.Pass f) :
    v.map _ _ (k.tram f) = k.turnsTram v f :=
  hf.reads.map_total k.store v

theorem contrast {J : I → Heart} {o : Air U J} {P : Coat.Program e m p o} {full}
    (h : P.Contrast v full) (hf : k.Pass f) (hg : k.Pass g) (e₀ : Exact k.reader f g)
    (ends : ∀ i, Exact (k.turns (P.play i)) f g) :
    Exact (k.turns v) f g := by
  rw [← exact_turnsTram_iff, ← hf.turns, ← hg.turns]
  refine h.exact hf.visible hg.visible (k.elen_line _)
    ?_ ?_
  · rw [← Mor.range_le_ker_iff, ExactA.iff_range.mp ((k.exact_tram_iff ..).mpr e₀)]
  · intro i
    rw [hf.turns, hg.turns, exact_turnsTram_iff]
    exact ends i

variable (k) {w : Strip e m} {s : p.Stock e} {j : x.idx}

abbrev Generated (s : p.Stock e) (f : x.Arr y) (w : Strip e m) :=
  (k.hem x).Generated k.store _ s (k.cells f) w

def select (a : w.Arr (k.line x)) (j : x.idx) : w.Arr (k.strip (x.atp j)) :=
  fun i => a i ≫ₐ (k.hem x).proj k.store j i

variable {k} {a : w.Arr (k.line x)}


theorem full (hf : k.Pass f)
    (ok : Solves k.reader f j)
    (ha : k.Generated s f w a) :
    (w.edge (k.strip (x.atp j)) (k.select a j)).range = (k.strip (x.atp j)).q.hi :=
  hf.reads.full (s := k.store) (x := k.hem x) (y := k.hem y) (w := w) (t := s) (a := a)
    j (reaches.full (k.arrows f) (j := j) ok) ha

theorem turns_full (hf : k.Pass f) (hg : k.Pass g)
    (c : Exact k.reader f g) (d : Exact (k.turns v) f g)
    (ok : Solves (k.turns v) f j)
    (ha : k.Generated s f w a)
    (hv : ∀ i, (v.film i).Redeems (s i)) :
    (v.edge w (k.strip (x.atp j)) (k.select a j)).range = (v.q (k.strip (x.atp j))).hi :=
  hf.reads.turn_full (s := k.store) (x := k.hem x) (y := k.hem y) (w := w) (t := s) (a := a)
    j v hg.reads (k.small _) (k.small _)
    ((exact_iff_runs (k.arrows f) (k.arrows g)).mpr c)
    ((exact_iff_runs (k.turnsArrows v f) (k.turnsArrows v g)).mpr d)
    (reaches.full (k.turnsArrows v f) (j := j) ok) ha hv

end Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

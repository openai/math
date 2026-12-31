module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Spray
public import OAI.NumberTheory.Langlands.WeightMonodromy.Cylinder
public import OAI.NumberTheory.Langlands.PassiveGraph

/-!
# Axis blocks and their micro arrows

A monochrome block column is a rotor on the page. Micro arrows on
its entries act via the micro graph projection; in PC coordinates
this is just the block graph with the corresponding scalar prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

variable {J K : Type}

section Matrix

variable {R I : Type} [Ring R] [DecidableEq I]
  [Fintype J] [Fintype K]
  (e : J ↪ I) (d : K ↪ I)

private theorem graph_sum (L : Matrix K J R) :
    graph e d L * prj (R := R) e =
      ∑ j, Matrix.single (e j) (e j) (1 : R) +
        ∑ j, ∑ k, Matrix.single (d k) (e j) (L k j) := by
  classical
  rw [graph, Matrix.add_mul]
  congr 1
  · have h : (1 : Matrix J J R) = ∑ j, Matrix.single j j 1 := by
      ext; simp [Matrix.one_apply, Matrix.sum_apply, Matrix.single, ite_and]
    rw [← Matrix.mul_one (inc (R := R) e), h, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => paste_single ..
  · conv_lhs => rw [L.matrix_eq_sum_single, Finset.sum_comm]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => paste_single ..

end Matrix

variable {r : Run}

/-- Coordinates of matching color. -/
def Run.cellEq (r : Run) {x : r.C.I} {b} (h : r.C.side x = b) (i) :
    r.Chip i (r.C.side x) ≃+ r.Chip i b :=
  h ▸ AddEquiv.refl _

def Run.get (r : Run) (x : r.C.I) {b} (h : r.C.side x = b) (i) :
    r.Page i →+ r.Chip i b :=
  (r.cellEq h i).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ x)

def Run.put (r : Run) (x : r.C.I) {b} (h : r.C.side x = b) (i) :
    r.Chip i b →+ r.Page i :=
  (AddMonoidHom.single _ x).comp (r.cellEq h i).symm

theorem Run.get_put (r : Run) (x : r.C.I) {b} (h : r.C.side x = b) (i) (z) :
    r.get x h i (r.put x h i z) = z := by simp [get, put]

theorem Run.get_put_ne (r : Run) {x y : r.C.I} {b c}
    (hx : r.C.side x = b) (hy : r.C.side y = c) (i) (hne : x ≠ y) (z) :
    r.get x hx i (r.put y hy i z) = 0 := by simp [get, put, hne]

/-- Two blocks of axes of a given color. -/
structure PairBlk (r : Run) (b : Bool) (J K : Type) where
  a : J ↪ r.C.I
  d : K ↪ r.C.I
  here : ∀ j, r.C.side (a j) = b
  there : ∀ k, r.C.side (d k) = b
  apart : Apart a d

def PairBlk.rotor {b} (P : PairBlk r b J K) (i) :
    WChip.Rotor (r.Page i) (r.Chip i b) J K where
  get j := r.get _ (P.here j) i
  put j := r.put _ (P.here j) i
  out k := r.get _ (P.there k) i
  diag _ _ := r.get_put ..
  off h := r.get_put_ne _ _ _ (P.a.injective.ne h)
  zero k j := r.get_put_ne _ _ _ (P.apart j k).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well

open Period PageMatrix EN
open scoped Ac

variable [Env] {r : Run} {W : ℕ → PosReal} (w : r.Spring W)

abbrev chipPort (i) (b : Bool) := (w.geo i).socket.cell (r.Chip i b)

namespace Tank

open BiproData

variable [SortTheorem] [UltraResults] [PatchTheorem]
  {u : ℕ → PosReal} {w} (t : w.Tank u) (M : ℕ → Type)

def bead {b c} (f : ∀ i, M i → Mor (w.chipPort i b) (w.chipPort i c)) : t.R M :=
  t.value M b c (t.patchbay.load M (t.X b) (t.X c) f)

theorem bead_one (b) : t.bead M (b := b) (c := b) (fun _ _ => aid _) = 1 :=
  (congrArg (t.value M b b) (t.patchbay.load_aid M (t.X b))).trans (t.value_aid M b)

private theorem act_single (y x : r.C.I)
    (f : Mor (t.port M (r.C.side x)) (t.port M (r.C.side y))) :
    t.act M (Matrix.single y x (t.value M _ _ f)) =
      (t.patchbay.chart M).proj x ≫ₐ f ≫ₐ (t.patchbay.chart M).incl y := by
  rw [← t.price]
  change ((t.patchbay.chart M).identify (fun j => t.trade M (r.C.side j))).actor _ = _
  rw [On.actor_single, On.identify_proj, On.identify_incl, Patchbay.price]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (t.trade M (r.C.side x)).inv, IsoA.inv_hom, Mor.aid_seq,
    ← Mor.seq_assoc (t.trade M (r.C.side y)).inv, IsoA.inv_hom, Mor.aid_seq]

theorem act_bead (x y : r.C.I) {b c} (hx : r.C.side x = b) (hy : r.C.side y = c)
    (f : ∀ i, M i → Mor (w.chipPort i b) (w.chipPort i c)) :
    t.act M (Matrix.single y x (t.bead M f)) =
      t.patchbay.loadEnd M t.Y (fun i m =>
        (w.geo i).socket.castMap (r.put x hx i) ≫ₐ
          f i m ≫ₐ (w.geo i).socket.castMap (r.get y hy i)) := by
  subst b c
  rw [bead, act_single, Patchbay.chart_proj, Patchbay.chart_incl]
  change t.patchbay.load M t.Y (t.X _) _ ≫ₐ _ ≫ₐ
    t.patchbay.load M (t.X _) t.Y _ = _
  rw [← Patchbay.load_seq, ← Patchbay.load_seq]
  rfl

theorem act_eye (x : r.C.I) {b} (hx : r.C.side x = b) :
    t.act M (Matrix.single x x 1) =
      t.patchbay.loadEnd M t.Y (fun i _ =>
        (w.geo i).socket.castMap (r.put x hx i) ≫ₐ
          (w.geo i).socket.castMap (r.get x hx i)) := by
  rw [← t.bead_one M b, t.act_bead M x x hx hx]
  simp only [Mor.aid_seq]

theorem act_graph {b} {J K : Type} [Fintype J] [Fintype K] (P : PairBlk r b J K)
    {L : Matrix K J (t.R M)}
    (f : ∀ i, M i → K → J → Mor (w.chipPort i b) (w.chipPort i b))
    (hf : ∀ k j, L k j = t.bead M (fun i m => f i m k j)) :
    t.act M (graph P.a P.d L * prj (R := t.R M) P.a) =
      t.patchbay.loadEnd M t.Y (fun i m => (P.rotor i).sail (f i m)) := by
  rw [graph_sum]
  simp only [hf, map_add, map_sum,
    t.act_eye M _ (P.here _), t.act_bead M _ _ (P.here _) (P.there _)]
  simp only [← map_sum, ← map_add]
  refine congrArg _ ?_
  funext i m
  simp only [Pi.add_apply, Finset.sum_apply]
  rfl

theorem bead_dye (p : ∀ i, M i) (b : Bool) (x : r.Dye b) :
    t.bead M (b := b) (c := b) (fun i _ => w.color b i (x i)) = (t.ink M p).dye b x :=
  (t.swash_apply M b (fun i _ => x i)).symm

theorem bead_stripe (x : r.Stripe) :
    t.bead M (b := false) (c := false) (fun i _ => w.swatch i x) = t.ribbon M x := by
  rw [bead, value_false, ribbon_load]

end Tank
end OAI.NumberTheory.Langlands.WeightMonodromy.Well

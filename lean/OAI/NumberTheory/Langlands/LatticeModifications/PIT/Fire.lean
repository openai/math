module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval

/-! # Raw wire evaluation and cells -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)

namespace Machine

section

variable (p : Pkt (M.N i) Grade)

@[instance_reducible]
def wireBipro : BiproData (fun j => M.base i (p.term j)) :=
  { p.bipro (M.R i) with
    obj := M.wire i p
    incl := M.into i p
    proj := M.off i p }

@[simp] theorem into_off (j) : M.into i p j ≫ₐ M.off i p j = aid _ :=
  (M.wireBipro i p).diag _

theorem into_off_ne {j k} (h : j ≠ k) : M.into i p j ≫ₐ M.off i p k = 0 :=
  (M.wireBipro i p).off h

theorem wire_total :
    ∑ j, M.off i p j ≫ₐ M.into i p j = aid _ :=
  (M.wireBipro i p).total

end

variable {p q r : Pkt (M.N i) Grade}

theorem into_fire (f : Mat (M.R i) (M.bench i).A p q) (j) :
    (M.bench i).F.map (M.into i p j) ≫ₐ M.fire i f =
      ∑ k, (f.at j k).eval ≫ₐ (M.bench i).F.map (M.into i q k) :=
  Mat.incl_eval f j

theorem fire_off (f : Mat (M.R i) (M.bench i).A p q) (k) :
    M.fire i f ≫ₐ (M.bench i).F.map (M.off i q k) =
      ∑ j, (M.bench i).F.map (M.off i p j) ≫ₐ (f.at j k).eval :=
  Mat.eval_proj f k

@[simp] theorem fire_cell (f : Mat (M.R i) (M.bench i).A p q) (j k) :
    (M.bench i).F.map (M.into i p j) ≫ₐ M.fire i f ≫ₐ (M.bench i).F.map (M.off i q k) =
      (f.at j k).eval :=
  Mat.eval_cell f j k

theorem fire_ext (f : Mat (M.R i) (M.bench i).A p q) {g}
    (h : ∀ j k, (M.bench i).F.map (M.into i p j) ≫ₐ g ≫ₐ (M.bench i).F.map (M.off i q k) =
      (f.at j k).eval) :
    M.fire i f = g :=
  Mat.eval_ext f h

theorem into_fire_rows (φ : p.idx → q.idx)
    (f : ∀ j, Ent (M.R i) (M.bench i).A (p.term j) (q.term (φ j))) (j) :
    (M.bench i).F.map (M.into i p j) ≫ₐ M.fire i (Mat.rows φ f) =
      (f j).eval ≫ₐ (M.bench i).F.map (M.into i q (φ j)) :=
  Mat.incl_eval_rows φ f j

theorem fire_cols_off (φ : q.idx → p.idx)
    (f : ∀ k, Ent (M.R i) (M.bench i).A (p.term (φ k)) (q.term k)) (k) :
    M.fire i (Mat.cols φ f) ≫ₐ (M.bench i).F.map (M.off i q k) =
      (M.bench i).F.map (M.off i p (φ k)) ≫ₐ (f k).eval :=
  Mat.eval_cols_proj φ f k

@[simp] theorem fire_seq (f : Mat (M.R i) (M.bench i).A p q)
    (g : Mat (M.R i) (M.bench i).A q r) :
    M.fire i (f.seq g) = M.fire i f ≫ₐ M.fire i g :=
  Mat.eval_seq f g

@[simp] theorem fire_id (p : Pkt (M.N i) Grade) : M.fire i (Mat.id _ _ p) = aid _ :=
  Mat.eval_id _ _ p

@[simp] theorem fire_add (f g : Mat (M.R i) (M.bench i).A p q) :
    M.fire i (f + g) = M.fire i f + M.fire i g :=
  Mat.eval_add f g

def linearFire (p q) : Mat (M.R i) (M.bench i).A p q →ₗ[ℚ]
    (M.bench i).Arr (M.wire i p) (M.wire i q) :=
  (AddMonoidHom.mk' _ (M.fire_add i)).toRatLinearMap

@[simp] theorem fire_zero (p q) : M.fire i (0 : Mat (M.R i) (M.bench i).A p q) = 0 :=
  map_zero (M.linearFire i p q)

@[simp] theorem fire_neg (f : Mat (M.R i) (M.bench i).A p q) :
    M.fire i (-f) = -M.fire i f :=
  map_neg (M.linearFire i p q) f

@[simp] theorem fire_sub (f g : Mat (M.R i) (M.bench i).A p q) :
    M.fire i (f - g) = M.fire i f - M.fire i g :=
  map_sub (M.linearFire i p q) f g

@[simp] theorem fire_sum {J : Type*} (s : Finset J) (f : J → Mat (M.R i) (M.bench i).A p q) :
    M.fire i (∑ j ∈ s, f j) = ∑ j ∈ s, M.fire i (f j) :=
  map_sum (M.linearFire i p q) f s

@[simp] theorem fire_smul (c : ℚ) (f : Mat (M.R i) (M.bench i).A p q) :
    M.fire i (c • f) = c • M.fire i f :=
  map_smul (M.linearFire i p q) c f

end Machine

variable {M} {p q r : Batch M.N}

namespace MX

@[simp] theorem fire_seq (f : MX M p q) (g : MX M q r) (i k) :
    (f.seq g).fire i k = f.fire i k ≫ₐ g.fire i k := by
  simp [fire]

@[simp] theorem fire_id (M : Machine I) (p) (i k) :
    (MX.id M p).fire i k = aid _ := by
  simp [fire, id_val]

@[simp] theorem fire_add (f g : MX M p q) (i k) :
    (f + g).fire i k = f.fire i k + g.fire i k := by
  simp [fire]

@[simp] theorem fire_zero (M : Machine I) (p q) (i k) :
    (0 : MX M p q).fire i k = 0 := by
  simp [fire]

@[simp] theorem fire_neg (f : MX M p q) (i k) :
    (-f).fire i k = -f.fire i k := by
  simp [fire]

@[simp] theorem fire_sub (f g : MX M p q) (i k) :
    (f - g).fire i k = f.fire i k - g.fire i k := by
  simp [fire]

@[simp] theorem fire_sum {J : Type*} (s : Finset J) (f : J → MX M p q) (i k) :
    (∑ j ∈ s, f j).fire i k = ∑ j ∈ s, (f j).fire i k := by
  simp [fire]

@[simp] theorem fire_smul (c : ℚ) (f : MX M p q) (i k) :
    (c • f).fire i k = c • f.fire i k := by
  simp [fire]

variable (a : Lamps M)

@[simp] theorem glow_seq (f : MX M p q) (g : MX M q r) (i k) :
    glow a (f.seq g) i k = glow a f i k ≫ₐ glow a g i k := by
  simp [glow]

@[simp] theorem glow_id (p) (i k) :
    glow a (MX.id M p) i k = aid _ := by
  simp [glow]

@[simp] theorem glow_add (f g : MX M p q) (i k) :
    glow a (f + g) i k = glow a f i k + glow a g i k := by
  simp [glow]

@[simp] theorem glow_zero (p q) (i k) :
    glow a (0 : MX M p q) i k = 0 := by
  simp [glow]

@[simp] theorem glow_neg (f : MX M p q) (i k) :
    glow a (-f) i k = -glow a f i k := by
  simp [glow]

@[simp] theorem glow_sub (f g : MX M p q) (i k) :
    glow a (f - g) i k = glow a f i k - glow a g i k := by
  simp [glow]

@[simp] theorem glow_sum {J : Type*} (s : Finset J) (f : J → MX M p q) (i k) :
    glow a (∑ j ∈ s, f j) i k = ∑ j ∈ s, glow a (f j) i k := by
  unfold glow; rw [fire_sum]
  exact map_sum ((a i).eye.view.mapLinear _ _) (fun j => (f j).fire i k) s

@[simp] theorem glow_smul (c : ℚ) (f : MX M p q) (i k) :
    glow a (c • f) i k = c • glow a f i k := by
  unfold glow; rw [fire_smul]
  exact AF.map_qsmul (a i).eye.view c (f.fire i k)

end MX

namespace Viewer

variable (v : Viewer M)

@[simp] theorem map_seq (f : MX M p q) (g : MX M q r) (i) :
    map v (f.seq g) i = map v f i ≫ₐ map v g i := by
  simp [map]

@[simp] theorem map_id (p) (i) :
    map v (MX.id M p) i = aid _ := by
  simp [map]

@[simp] theorem map_add (f g : MX M p q) (i) :
    map v (f + g) i = map v f i + map v g i := by
  simp [map]

@[simp] theorem map_zero (p q) (i) :
    map v (0 : MX M p q) i = 0 := by
  simp [map]

@[simp] theorem map_neg (f : MX M p q) (i) :
    map v (-f) i = -map v f i := by
  simp [map]

@[simp] theorem map_sub (f g : MX M p q) (i) :
    map v (f - g) i = map v f i - map v g i := by
  simp [map]

@[simp] theorem map_sum {J : Type*} (s : Finset J) (f : J → MX M p q) (i) :
    map v (∑ j ∈ s, f j) i = ∑ j ∈ s, map v (f j) i := by
  simp [map]

@[simp] theorem map_smul (c : ℚ) (f : MX M p q) (i) :
    map v (c • f) i = c • map v f i := by
  simp [map]

end Viewer

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PadRect
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.ActionA.Functor
public import OAI.NumberTheory.Langlands.ActionA.Cyl
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Plugs between two realizations

Given an identification between two realization functors at a left
wire, we can extend to an identification at tensor products with any
right wire. Here we compute with the induced discrepancy on masks and
the naturality defect.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

variable {D : Ac} [Abel D] [Measured D]

section
variable {X Y X' Y' : D} (f g : Mor X Y)

lemma dist_two (U K V : Sb X) {d} (a : (len D).sbDist U K ≤ d)
    (b : (len D).sbDist V K ≤ d) :
    (len D).sbDist U V ≤ 2 * d := by
  rw [(len D).sbDist_comm] at b
  rw [two_mul]
  exact ((len D).sbDist_triangle ..).trans (add_le_add a b)

lemma dist_push_two (U : Sb X) :
    (len D).sbDist (f.push U) (g.push U) ≤ 2 * (len D).rk (f-g) := by
  let K := U ⊓ (f-g).ker
  have eq : f.push K = g.push K := by
    have z : K.incl ≫ₐ f = K.incl ≫ₐ g := by
      rw [← sub_eq_zero, ← Mor.seq_sub, ← Mor.range_le_ker_iff, Sb.range_incl]
      exact inf_le_right
    rw [← K.range_incl, ← Mor.range_seq, ← Mor.range_seq, z]
  have le : (len D).sbDist U K ≤ (len D).rk (f-g) := by
    have h := (len D).sbDist_inf_right ⊤ (f-g).ker U
    rw [inf_top_eq, (len D).sbDist_comm ⊤, (len D).sbDist_of_le le_top,
      Length.sb_top, ← (len D).ker_add_rk (f-g), add_sub_cancel_left] at h
    exact h
  apply dist_two _ (f.push K)
  · exact ((len D).sbDist_push ..).trans le
  rw [eq]
  exact ((len D).sbDist_push ..).trans le

lemma dist_pull_two (U : Sb Y) :
    (len D).sbDist (f.pull U) (g.pull U) ≤ 2 * (len D).rk (f-g) := by
  let K := U ⊔ (f-g).range
  have eq : f.pull K = g.pull K := by
    have z : f ≫ₐ K.proj = g ≫ₐ K.proj := by
      rw [← sub_eq_zero, ← Mor.sub_seq, ← Mor.range_le_ker_iff, Sb.ker_proj]
      exact le_sup_right
    rw [← K.ker_proj, ← Mor.ker_seq, ← Mor.ker_seq, z]
  have le : (len D).sbDist U K ≤ (len D).rk (f-g) := by
    have h := (len D).sbDist_sup_right ⊥ (f-g).range U
    rw [sup_bot_eq, (len D).sbDist_of_le bot_le, Length.sb_bot, sub_zero] at h
    exact h
  apply dist_two _ (f.pull K)
  · exact ((len D).sbDist_pull ..).trans le
  rw [eq]
  exact ((len D).sbDist_pull ..).trans le

lemma dist_push_sq (f : Mor X Y) (g : Mor X' Y') (s : Mor X X') (t : Mor Y Y')
    (U : Sb X) (V : Sb X') :
    (len D).sbDist (t.push (f.push U)) (g.push V) ≤
      2 * (len D).rk (f ≫ₐ t - s ≫ₐ g) + (len D).sbDist (s.push U) V := by
  rw [← Mor.seq_push]
  apply ((len D).sbDist_triangle _ ((s ≫ₐ g).push U) _).trans
  apply add_le_add (dist_push_two ..)
  rw [Mor.seq_push]
  exact (len D).sbDist_push ..

lemma dist_pull_sq (f : Mor X Y) (g : Mor X' Y') (s : IsoA X X') (t : IsoA Y Y')
    (U : Sb Y) (V : Sb Y') :
    (len D).sbDist (s.hom.push (f.pull U)) (g.pull V) ≤
      2 * (len D).rk (f ≫ₐ t.hom - s.hom ≫ₐ g) + (len D).sbDist (t.hom.push U) V := by
  rw [← dist_pull_iso s, s.hom_monic.pull_push, ← Mor.seq_pull]
  apply ((len D).sbDist_triangle _ ((s.hom ≫ₐ g).pull (t.hom.push U)) _).trans
  apply add_le_add _ ((len D).sbDist_pull ..)
  have := dist_pull_two (f ≫ₐ t.hom) (s.hom ≫ₐ g) (t.hom.push U)
  rwa [Mor.seq_pull, t.hom_monic.pull_push] at this

end

variable {A : Ac} [Tensor A] {T : ActionA D A}
  {i j : ModFun (regular A) T} {X X' Y Y' : A}

abbrev Plug (i j : ModFun (regular A) T) (X : A) := IsoA (i X) (j X)

namespace Plug

variable (p : Plug i j X) (q : Plug i j X')

def defect (f : Mor X X') : ℝ :=
  (len D).rk (i.map f ≫ₐ q.hom - p.hom ≫ₐ j.map f)

def extend (Y : A) : Plug i j (X ⊗ₒ Y) :=
  (i.move X Y).symm.trans (((T.right Y).iso p).trans (j.move X Y))

def via (e : IsoA X X') : Plug i j X' :=
  (i.iso e.symm).trans (p.trans (j.iso e))

omit [Abel D] [Measured D] in
lemma extend_eq (Y : A) :
    (i.move X Y).hom ≫ₐ (p.extend Y).hom =
      T.map p.hom (aid Y) ≫ₐ (j.move X Y).hom :=
  (i.move X Y).hom_inv_seq _

omit [Abel D] [Measured D] in
private lemma diff (f : Mor X X') (g : Mor Y Y') :
    (i.move X Y).hom ≫ₐ
      (i.map (f ⊗ₐ g) ≫ₐ (q.extend Y').hom -
        (p.extend Y).hom ≫ₐ j.map (f ⊗ₐ g)) =
      (T.right Y).map (i.map f ≫ₐ q.hom - p.hom ≫ₐ j.map f) ≫ₐ
        T.map (aid _) g ≫ₐ (j.move X' Y').hom := by
  change _ ≫ₐ (i.map ((regular A).map f g) ≫ₐ _ - _ ≫ₐ j.map ((regular A).map f g)) = _
  rw [Mor.seq_sub, ← Mor.seq_assoc, ← i.natural, Mor.seq_assoc, q.extend_eq,
    ← Mor.seq_assoc (i.move X Y).hom, p.extend_eq, Mor.seq_assoc, ← j.natural]
  rw [AF.map_sub]
  suffices ∀ a : Mor (i X) (j X'),
      (T.right Y).map a ≫ₐ T.map (aid _) g = T.map a g by
    rw [Mor.sub_seq]
    simp only [← Mor.seq_assoc, this, ← T.map_seq, Mor.aid_seq, Mor.seq_aid]
  intro a
  change T.map _ _ ≫ₐ _ = _
  rw [← T.map_seq, Mor.seq_aid, Mor.aid_seq]

lemma defect_extend [Abel A] [Measured A] (h : T.IsMeasured)
    (f : Mor X X') (g : Mor Y Y') :
    (p.extend Y).defect (q.extend Y') (f ⊗ₐ g) ≤ len A Y * p.defect q f := by
  unfold defect
  rw [← (len D).rk_epic_seq (i.move X Y).hom_epic, p.diff q f g,
    ← (h.right_scales Y).rk_mul]
  exact (len D).rk_seq_le_left ..

omit [Abel D] [Measured D] in
lemma extend_nat (g : Mor Y Y') :
    i.map (X ◁ₐ g) ≫ₐ (p.extend Y').hom =
      (p.extend Y).hom ≫ₐ j.map (X ◁ₐ g) := by
  apply sub_eq_zero.mp
  apply (i.move X Y).hom_isIso.cancel_left.mp
  rw [p.diff]
  simp

variable [Abel A]

def gap (U : Sb X) : ℝ :=
  (len D).sbDist (p.hom.push (i.toAF.sub U)) (j.toAF.sub U)

lemma gap_bot : p.gap ⊥ = 0 := by
  rw [gap, AF.sub_bot, AF.sub_bot, Mor.push_bot, Length.sbDist_self]

lemma gap_top : p.gap ⊤ = 0 := by
  rw [gap, AF.sub_top, AF.sub_top, Mor.push_top, p.hom_epic.range, Length.sbDist_self]


variable (hi : i.toAF.Exact) (hj : j.toAF.Exact)
include hi hj

lemma gap_inf (U V : Sb X) : p.gap (U ⊓ V) ≤ p.gap U + p.gap V := by
  rw [gap, hi.sub_inf, hj.sub_inf, p.hom_monic.push_inf]
  exact (len D).sbDist_inf ..

lemma gap_sup (U V : Sb X) : p.gap (U ⊔ V) ≤ p.gap U + p.gap V := by
  rw [gap, hi.sub_sup, hj.sub_sup, Mor.push_sup]
  exact (len D).sbDist_sup ..

lemma gap_pull (f : Mor X X') (U) : p.gap (f.pull U) ≤ 2 * p.defect q f + q.gap U := by
  rw [gap, hi.sub_pull, hj.sub_pull]
  exact dist_pull_sq ..

lemma gap_push (f : Mor X X') (U) : q.gap (f.push U) ≤ 2 * p.defect q f + p.gap U := by
  rw [gap, hi.sub_push, hj.sub_push]
  exact dist_push_sq ..

end Plug
end OAI.NumberTheory.Langlands.LatticeModifications.Pair

end

/-!
# Extending plugs to the right
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plug

open CategoryTheory.Langlands

open scoped Ac
open ActionA

variable {A : Ac} [Tensor A] {D : Ac} {T : ActionA D A}
  {i j : ModFun (regular A) T} {X X' : A} (p : Plug i j X)

lemma via_eq (e : IsoA X X') :
    i.map e.hom ≫ₐ (p.via e).hom = p.hom ≫ₐ j.map e.hom :=
  (i.iso e).hom_inv_seq _

lemma extend_assoc (Y Z : A) :
    i.map (tAssoc X Y Z).hom ≫ₐ (p.extend (Y ⊗ₒ Z)).hom =
      ((p.extend Y).extend Z).hom ≫ₐ j.map (tAssoc X Y Z).hom := by
  let e := (T.iso (i.move X Y) (.refl Z)).trans (i.move _ _)
  apply e.hom_isIso.cancel_left.mp
  change (T.map _ (aid Z) ≫ₐ (i.move _ _).hom) ≫ₐ
      (i.map ((regular A).assoc X Y Z).hom ≫ₐ _) =
    (T.map _ (aid Z) ≫ₐ (i.move _ _).hom) ≫ₐ _ ≫ₐ j.map ((regular A).assoc X Y Z).hom

  rw [← Mor.seq_assoc, Mor.seq_assoc _ _ (i.map _), i.assoc, Mor.seq_assoc, extend_eq]
  conv =>
    rhs
    rw [Mor.seq_assoc, ← Mor.seq_assoc (i.move _ _).hom, extend_eq, Mor.seq_assoc,
      ← Mor.seq_assoc, ← T.map_seq, Mor.aid_seq, extend_eq]
  have h := T.assoc_nat p.hom (aid Y) (aid Z)
  rw [tMap_aid] at h
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, ← j.assoc, ← Mor.seq_assoc, ← T.map_seq,
    Mor.aid_seq]

lemma extend_via (e : IsoA X X') (Y : A) :
    i.map (e.hom ▷ₐ Y) ≫ₐ ((p.via e).extend Y).hom =
      (p.extend Y).hom ≫ₐ j.map (e.hom ▷ₐ Y) := by
  apply (i.move X Y).hom_isIso.cancel_left.mp
  change _ ≫ₐ (i.map ((regular A).map e.hom (aid Y)) ≫ₐ _) =
    _ ≫ₐ (_ ≫ₐ j.map ((regular A).map e.hom (aid Y)))
  rw [← Mor.seq_assoc, ← i.natural, Mor.seq_assoc, extend_eq, ← Mor.seq_assoc,
    ← T.map_seq, via_eq, T.map_seq, Mor.seq_assoc, j.natural, ← Mor.seq_assoc,
    ← extend_eq, Mor.seq_assoc]

variable [Abel D]

lemma cyl_extend (Y : A) (h : (T.right Y).Exact) (K : Sb (i X)) :
    (p.extend Y).hom.push (i.cyl Y K) = j.cyl Y (p.hom.push K) := by
  unfold ModFun.cyl
  rw [← Mor.seq_push, extend_eq, Mor.seq_push, h.sub_push]
  rfl

variable [Abel A]

lemma _root_.OAI.NumberTheory.Langlands.ActionA.ModFun.cyl_sub
    (i : ModFun (regular A) T) (Y : A) (U : Sb X)
    (hy : (tRight Y).Exact) (hi : i.toAF.Exact) :
    i.toAF.sub ((tRight Y).sub U) = i.cyl Y (i.toAF.sub U) := by
  let e : AI (i.toAF.seq (T.right Y)) ((tRight Y).seq i.toAF) :=
    ⟨(i.move · Y), fun f => i.natural f (aid Y)⟩
  have h := e.push_sub U
  rw [hi.seq_sub, hy.seq_sub] at h
  exact h.symm

variable [Measured D]

lemma gap_push_iso (q : Plug i j X') (hi : i.toAF.Exact) (hj : j.toAF.Exact)
    (e : IsoA X X') (sq : i.map e.hom ≫ₐ q.hom = p.hom ≫ₐ j.map e.hom)
    (U : Sb X) : q.gap (e.hom.push U) = p.gap U := by
  unfold gap
  rw [hi.sub_push, hj.sub_push, ← Mor.seq_push, sq, Mor.seq_push]
  exact dist_push_iso (j.iso e) _ _

variable [Measured A] [TensorExact A]
  (hi : i.toAF.Exact) (hj : j.toAF.Exact) (m : T.IsMeasured)

include hi hj m

lemma gap_extend (Y : A) (U : Sb X) :
    (p.extend Y).gap ((tRight Y).sub U) = len A Y * p.gap U := by
  have hy := tRight_exact Y
  unfold gap
  rw [i.cyl_sub Y _ hy hi, j.cyl_sub Y _ hy hj, cyl_extend _ _ (m.right_exact Y)]
  unfold ModFun.cyl
  rw [dist_push_iso, (m.right_scales Y).sbDist_mul]

lemma gap_padR {Y} (B : A) (U : Sb (X ⊗ₒ Y)) :
    (p.extend (Y ⊗ₒ B)).gap (padR B U) = len A B * (p.extend Y).gap U :=
  (gap_push_iso _ _ hi hj _ (p.extend_assoc Y B) _).trans
    (gap_extend _ hi hj m B U)

omit hi hj m [TensorExact A] in
lemma gap_change (U V : Sb X) (si : i.toAF.Scales 1) (sj : j.toAF.Scales 1) :
    p.gap U ≤ p.gap V + 2 * (len A).sbDist U V := by
  let x (W : Sb X) := p.hom.push (i.toAF.sub W)
  let y (W : Sb X) := j.toAF.sub W
  calc
    _ ≤ (len D).sbDist (x U) (x V) +
        (p.gap V + (len D).sbDist (y V) (y U)) :=
      ((len D).sbDist_triangle ..).trans (add_le_add le_rfl ((len D).sbDist_triangle ..))
    _ = _ := by
      unfold x y
      rw [dist_push_iso, si.sbDist_eq, sj.sbDist_eq, (len A).sbDist_comm V,
        two_mul, add_left_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plug

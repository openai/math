module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket
public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Rees transfer for a finite cube

Compare differential rank at the evaluated and original tracks.
At a layer where the original image lies in the next kernel, fullness
(demand covered by supply, for top/bottom) pulls back.

Only uses earned edges over the window quiver. In particular we don't
require either differential to arise from spanning cube relations in
the annual reader, nor do we require exactness in other layers.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Cube
open scoped Ac

variable {X : Type*} {E : X → X → Type*}

namespace Track

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]

/-- No less rank than, on every finite matrix of paths. -/
structure Precedes (f : Track E C) (g : Track E D) : Prop where
  length : ∀ x, len C (f.obj x) = len D (g.obj x)
  rank {I K : Type} [Finite I] [Finite K] {x : I → X} {y : K → X}
    (a : ∀ k i, Form E (x i) (y k)) :
    (len D).rk (g.matrix a) ≤ (len C).rk (f.matrix a)


lemma matrix_unit (f : Track E C) {x y : X} (a : Form E x y) :
    (len C).rk (f.matrix (x := fun _ : Unit => x) (y := fun _ : Unit => y)
      (fun _ _ => a)) = (len C).rk (f.val a) := by
  trans (len C).rk (bipro.map (fun _ : Unit => f.val a))
  · congr 1
    exact bipro.ext fun | (), () => by simp [matrix]
  · rw [Length.rk_bipro_map]
    simp

variable {f : Track E C} {g : Track E D}

lemma Precedes.one (h : f.Precedes g) {x y} (a : Form E x y) :
    (len D).rk (g.val a) ≤ (len C).rk (f.val a) := by
  rw [← matrix_unit, ← matrix_unit]
  exact h.rank _

variable {n : ℕ} {x : Vtx n → X}
  (e : ∀ s t, Edge s t → E (x s) (x t))

abbrev tape (f : Track E C) :=
  fun s t (z : Edge s t) => f.map (e s t z)
abbrev wire (x : Vtx n → X) (f : Track E C) := fun s => f.obj (x s)
abbrev differential (f : Track E C) := diff (f.wire x) (f.tape e)
abbrev claim (f : Track E C) :=
  demand (f.wire x) (f.tape e) (fun _ => ⊤) (fun _ => ⊥)
abbrev grant (f : Track E C) :=
  supply (f.wire x) (f.tape e) (fun _ => ⊤) (fun _ => ⊥)

private def multiple {s t : X} (a : Form E s t) : ℕ → Form E s t
  | 0 => .zero
  | k+1 => .add (multiple a k) a

private def coeff {s t : X} (a : Form E s t) : ℤ → Form E s t
  | .ofNat k => multiple a k
  | .negSucc k => .neg (multiple a (k+1))

open Classical in
private def row (s t : Vtx n) : Form E (x s) (x t) :=
  if h : Edge s t then coeff (.edge (e s t h)) (sign s t) else .zero

omit [Abel C] [Measured C] in
private lemma differential_eq (f : Track E C) (k) :
    f.differential e k =
    f.matrix (x := fun a : Layer n k => x a) (y := fun a : Layer n (k+1) => x a)
      (fun t s => row e s t) := by
  refine bipro.ext fun t s => ?_
  rw [differential, entry_diff, matrix, bipro.entry_matrix]
  by_cases z : Edge s.val t.val
  · have m (r : Form E (x s) (x t)) (k) : f.val (multiple r k) = k • f.val r := by
      induction k with
      | zero => simp [multiple, val]
      | succ k ih => rw [multiple, val, ih, succ_nsmul]
    rw [inc_edge z, row, dite_eq_left z]
    cases sign s.val t.val with
    | ofNat k => rw [coeff, m]; exact natCast_zsmul _ _
    | negSucc k => rw [coeff, val, m, show Int.negSucc k = -(k.succ : ℤ) from rfl, neg_smul, natCast_zsmul]
                   rfl
  · rw [inc_zero z, row, dite_eq_right z, val]

lemma Precedes.diff (h : f.Precedes g) (k) :
    (len D).rk (g.differential e k) ≤ (len C).rk (f.differential e k) := by
  rw [differential_eq, differential_eq]
  exact h.rank _


omit [Measured C] in
lemma claim_eq (f : Track E C) (k) :
    f.claim e k = (f.differential e k).ker := by
  simp [claim, demand, layerCut, differential]

omit [Measured C] in
lemma grant_zero (f : Track E C) : f.grant e 0 = ⊥ := by
  simp [grant, supply, layerCut]

omit [Measured C] in
lemma grant_succ (f : Track E C) (k) :
    f.grant e (k+1) = (f.differential e k).range := by
  simp [grant, supply, layerCut, differential]

lemma Precedes.claim (h : f.Precedes g) (k) :
    (len C).sb (f.claim e k) ≤ (len D).sb (g.claim e k) := by
  rw [claim_eq, claim_eq]
  have z : len C (bipro (fun s : Layer n k => f.wire x s)) =
      len D (bipro (fun s : Layer n k => g.wire x s)) := by
    classical
    rw [Length.apply_bipro, Length.apply_bipro]
    simp only [wire, h.length]
  exact le_of_add_le_add_right
    ((add_le_add_right (h.diff e k) _).trans (by rw [Length.ker_add_rk, Length.ker_add_rk, z]))


lemma Precedes.grant (h : f.Precedes g) (k) :
    (len D).sb (g.grant e k) ≤ (len C).sb (f.grant e k) := by
  cases k with
  | zero => simp [grant_zero]
  | succ k => rw [grant_succ, grant_succ]; exact h.diff e k

lemma Precedes.clear (h : f.Precedes g) (k)
    (ok : f.grant e k ≤ f.claim e k) (clr : g.claim e k ≤ g.grant e k) :
    f.claim e k ≤ f.grant e k :=
  le_of_eq ((len_faithful _).sb_eq ok (le_antisymm ((len _).sb_mono ok)
    (((h.claim e k).trans ((len _).sb_mono clr)).trans (h.grant e k)))).symm

omit [Abel C] [Measured C] in
lemma Hom.diff_comm {f g : Track E C} (u : Hom f g) (k) :
    f.differential e k ≫ₐ bipro.map (fun s => u.app (x s)) =
      bipro.map (fun s : Layer n k => u.app (x s)) ≫ₐ g.differential e k := by
  rw [differential_eq, differential_eq]
  exact u.matrix_comm _

omit [Measured C] in
lemma Joint.closed {I : Type*} {f g : Track E C} {u : I → Hom f g}
    (h : Joint u) (k)
    (z : f.grant e k ≤ f.claim e k) :
    g.grant e k ≤ g.claim e k := by
  cases k with
  | zero => rw [grant_zero]; exact bot_le
  | succ k =>
    rw [grant_succ, claim_eq, Mor.range_le_ker_iff] at z ⊢
    refine bipro.ext_out fun s => h _ (fun i => ?_)

    rw [← Mor.seq_assoc, ← bipro.incl_map (fun s => (u i).app (x s.val)) s, Mor.seq_assoc]
    rw [← Mor.seq_assoc _ (g.differential e k), ← Hom.diff_comm, Mor.seq_assoc, ← Hom.diff_comm,
      ← Mor.seq_assoc (f.differential e k), z]
    simp

end Track

namespace Bourse
open Peak PIT Supply Wall

variable {r : Roster} {S : Wall.Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {H : Heart} {K : Type}
  (b : Bourse x y H K) (p : Duo x y v)
  (P : High v) (R : Crown v)

@[instance_reducible]
def root (h : ℚ) : Track (b.Edge p P h) H.C where
  obj a := b.base.obj a
  map e := b.base.map e.val

namespace Valid

variable {b p P R} [Serre.Available.{0}] (vld : b.Valid p P R) {h : ℚ}
include vld

def map (vld : b.Valid p P R) (j : Window h) (k : K) :
    Track.Hom (b.root p P h) (b.fiber p P h j) where
  app a := b.beta j k a
  natural e := vld.natural j k e

theorem covers (j : Window h) : Track.Joint (vld.map j) :=
  fun a => vld.joint j a


lemma precedes (j : Window h) :
    (b.fiber p P h j).Precedes (b.limit p P R h j) := by
  obtain ⟨D,T,V,U,F,_,_,ex,l,c⟩ := vld.bridges
  have sc : F.Scales 1 := ⟨ex, by simp [l], zero_le_one⟩
  constructor
  · intro x
    have t := (c h).len_eq j x
    exact t.symm.trans (l _)
  · intro I K _ _ x y a
    have t := (c h).matrix_rk a j
    rw [Track.rk_post_matrix, sc.rk_eq] at t
    exact t

/-- Transfer of KS at layer k for any vertex family
and any window-earned tapes on the cube edges. -/
lemma clear (j : Window h) {n : ℕ} {w : Vtx n → Bracket.Log p h}
    (e : ∀ s t, Cube.Edge s t → b.Edge p P h (w s) (w t))
    (k)
    (ok : (b.root p P h).grant e k ≤ (b.root p P h).claim e k)
    (clr : (b.limit p P R h j).claim e k ≤ (b.limit p P R h j).grant e k) :
    (b.fiber p P h j).claim e k ≤ (b.fiber p P h j).grant e k :=
  (vld.precedes j).clear e k ((vld.covers j).closed e k ok) clr


lemma rk (j : Window h) {x y} (ox : Bracket.Open p h x) (oy : Bracket.Open p h y)
    {f} (e : b.Earns p P h x y f) :
    (len R.heart.C).rk
       (R.map (Bracket.upper p x j) (Bracket.upper p y j) (Bracket.amplify v f)) ≤
      (len H.C).rk ((b.delta j).map f) :=
  (vld.precedes j).one (x := ⟨x,ox⟩) (y := ⟨y,oy⟩) (.edge ⟨f,e⟩)

end Valid
end Bourse
end OAI.NumberTheory.Langlands.LatticeModifications.Rees

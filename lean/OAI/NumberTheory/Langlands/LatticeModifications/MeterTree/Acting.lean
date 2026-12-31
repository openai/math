module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Actor
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor.VisorBack
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor.VisorOpaque

/-!
# Dispatching inserts

Transport each carry-state lattice to physical columns, using the visor.
The lift of an output state is then visible precisely in the next layer.
The helper rescaling accounts for edge twist; phase accounts for price units.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Hasse Visor

variable {T : MeterTree} {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

variable {D L : ℕ} {m : ℤ} {F : T.Tariff} {l : T.Lane} {Y : ℕ → Fr p ι}

variable (D L m F l Y) in
structure Dramatis where
  n : ℕ
  e : Fin n ≃ ι
  W : Glass p n
  margin : (basePair D W).Margin T.b
  paths (k : ℕ) (hk : k < L) : Y (k+1) = Y k * twirl (m - k*D) (refocus e W)
  s : Sig T.b n
  g : (basePair D W).Graph s
  δ : s.State → Fin T.B → ℝ
  read : Tape.read s = F.read l
  loss : Tape.write s δ = F.loss l
  priced (i j) : Portico (g.C i j.castSucc).sub ((basePair D W).rail T.b j.succ).sub
        (g.C i j.succ).sub (g.U i j).sub LinearMap.id
        (s.rank (s.go i j)) (δ i j)

namespace Dramatis

open ArithmeticGeometry.Langlands

variable (S : Dramatis D L m F l Y)

abbrev x := basePair D S.W

local notation "Lat'" => Lat p S.n (unitBall (Tilt p (Cp p)))

def view (k : ℕ) (X : Lat') :=
  visible S.e (m-k*D) (Y k) X

lemma see (k) : S.view k S.x.M = columnsOf (Y k) := visible_std ..

lemma back (k : ℕ) (hk : k < L) (X : Lat') :
    S.view k (S.x.back X) = S.view (k+1) X := by
  rw [view, visible_back, ← S.paths _ hk, view]
  rw [show m - ((k+1:ℕ):ℤ)*D = m-k*D-D by push_cast; ring]

lemma seeN (k : ℕ) (hk : k < L) : S.view k S.x.N = columnsOf (Y (k+1)) := by
  rw [Pair.N, S.back k hk, S.see]

lemma fits {X Z : Lat'} {a : ℤ} (k : ℕ) (h : shrinkBy a X ≤ Z) :
    FitsIn a (S.view k X) (S.view k Z) :=
  fun _ hx => visible_mono _ _ _ h ((mem_visible ..).mpr hx)

lemma r_le (i) : S.g.R i ≤ S.x.M :=
  (S.g.R_mono le_top).trans_eq S.g.R_top

lemma c_le (i j) : S.g.C i j ≤ S.x.M := by
  induction j using Fin.induction with
  | zero => rw [S.g.C_zero]; exact S.r_le i
  | succ j ih => exact (S.g.C_step i j).le.trans ih

lemma margin' : shrinkBy T.b S.x.N ≤ S.x.M :=
  le_trans (shrinkBy_anti S.x.N (show (T.b:ℤ)-1 ≤ T.b by omega))
    (S.margin.last.trans (shrinkBy_one_le _))

lemma boundN : Bounded S.x.N :=
  (bounded_std.shrink _).mono ((shrinkBy_le_iff ..).mp S.margin')

lemma boundU (i j) : Bounded (S.g.U i j) := by
  refine (S.boundN.shrink ((j.val:ℤ)-T.b)).mono ?_
  exact shrinkBy_mono _ ((Lat.shrinkHom_gauge _).mono (Lat.map_mono _ (S.r_le _)))

include S in
lemma bound (k : ℕ) (hk : k ≤ L) :
    FitsIn ((T.b:ℤ)*k) (columnsOf (Y k)) (columnsOf (Y 0)) := by
  -- include S
  induction k with
  | zero => simpa using FitsIn.refl
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm]
    refine FitsIn.trans ?_ (ih (Nat.le_of_succ_le hk))
    rw [← S.seeN k hk, ← S.see]
    exact S.fits k S.margin'

def idx (w : T.Path) := S.s.run (lineage w)

def carrier (w : T.Path) (j) :=
  S.view w.length (shrinkBy (T.turn w) (S.g.C (S.idx w) j))

lemma cap (w : T.Path) (j) :
    FitsIn 1 (S.carrier w j) (columnsOf (Y w.length)) := by
  rw [← S.see]
  apply S.fits
  rw [← shrinkBy_add]
  refine le_trans (shrinkBy_anti _ (show 0 ≤ 1 + T.turn w by linarith [(turn_bound l w).1])) ?_
  beta_reduce
  rw [shrinkBy_zero]
  exact S.c_le _ _

lemma root : S.carrier [] 0 = columnsOf (Y 0) := by
  rw [carrier, S.g.C_zero, turn, shrinkBy_zero]
  change S.view 0 (S.g.R ⊤) = _
  rw [S.g.R_top]; exact S.see 0

lemma tail (w : T.Path) (hw : w.length < L) :
    S.carrier (none :: w) 0 = S.carrier w (Fin.last _) := by
  rw [carrier, carrier, List.length_cons, S.g.C_zero, S.g.C_last, turn,
    ← S.back _ hw, Pair.back_shrink]
  change S.view _ (shrinkBy _ (S.x.back (S.g.R ⊤))) = _
  rw [S.g.R_top, Pair.rail, ← shrinkBy_add]
  have : (((Fin.last (2*T.b)).val:ℤ) - T.b) = T.b := by simp; omega
  rw [this]
  rfl

lemma child (w : T.Path) (i) :
    S.carrier (some i :: w) 0 =
      S.view (w.length+1) (shrinkBy (-1) (S.g.R (S.s.go (S.idx w) i))) := by
  rw [carrier, S.g.C_zero, idx, lineage, S.s.run_cons]; rfl

lemma opac (w : T.Path) (i) (v : ι → FrameC p) (q : ℚ)
    (hv : (p : ℚ) • v ∈ columnsOf (Y (w.length+1)))
    (hq : boxBracket p q • v ∈ S.carrier (some i::w) 0) :
    v ∈ S.carrier (some i::w) 0 := by
  rw [S.child] at hq ⊢
  apply squeeze _ _ _ _ _ q _ hq
  rw [← S.see] at hv
  exact visible_mono _ _ _ ((shrinkBy_le_iff ..).mp (S.g.R_step _).le) hv

def shift (T : MeterTree) (j : Fin T.B) : ℤ := -((j.val:ℤ)+1 - T.b)

lemma slot (k : ℕ) (hk : k < L) (j : Fin T.B) :
    S.view k (shrinkBy (shift T j) (S.x.rail T.b j.succ)) =
      columnsOf (Y (k+1)) := by
  rw [Pair.rail, ← shrinkBy_add,
    show shift T j + ((j.succ.val:ℤ)-T.b) = 0 by simp [shift], shrinkBy_zero, S.seeN _ hk]

lemma out (w : T.Path) (hw : w.length < L) (j : Fin T.B) :
    S.view w.length (shrinkBy (shift T j) (S.g.U (S.idx w) j)) =
      S.carrier (some j :: w) 0 := by
  rw [S.child, ← S.back _ hw, Pair.back_shrink, Pair.Graph.U, Pair.lift, ← shrinkBy_add,
    show shift T j + ((j.val:ℤ)-T.b) = -1 by unfold shift; ring]

lemma actor : Actor D L m F l Y S.carrier where
  bound := S.bound
  cap w _ j := S.cap w j
  root := S.root
  next := S.tail
  opac w _ := S.opac w
  insert e _ he := by
    rw [← S.slot _ he e.slot, ← S.out _ he, ←S.loss, ←S.read, read_eq_write]
    exact portico_scaled _ _ _ (S.priced (S.idx e.path) e.slot)
      (bounded_std.mono (S.c_le _ _)) (S.boundU _ _) _ _ _
      (by unfold Edge.twist shift; ring)

end Dramatis

public theorem acting (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : MeterTree) : Acting p ι T := by
  intro D L m F l Y h
  rcases L.eq_zero_or_pos with rfl|hl
  · refine ⟨fun w _ => columnsOf (Y w.length), ?_, fun _ _ _ => FitsIn.refl.mono zero_le_one,
      rfl, fun _ hw => False.elim (by omega), fun _ _ he => False.elim (by omega),
      fun _ hw => False.elim (by omega)⟩
    rintro _ hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa using FitsIn.refl
  · obtain ⟨n, W, e, ⟨hm, s, δ, g, hr, hf, hp⟩, hy⟩ := h hl
    let S : Dramatis D L m F l Y := ⟨n, e, W, hm, hy, s, g, δ, hr, hf, hp⟩
    exact ⟨_, S.actor⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

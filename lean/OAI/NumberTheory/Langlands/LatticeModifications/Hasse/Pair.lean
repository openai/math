module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.AG.Power

/-!
# Hasse pair and incidence graph (perfect rings)

A lattice M, Q^{-1} = T ∘ F^{-D}. Transport arrows may vary T
if preserving N = Q^{-1}M and the residual zip.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {D b n : ℕ}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Pair data. -/
@[ext] structure Pair (p : ℕ) [Fact p.Prime] (_D n : ℕ)
    (A : Type) [CommRing A] where
  M : Lat p n A
  T : MatUnit n (Ghost p A)

namespace Pair

variable [ZeroCast A p] [PerfectRing A p]
  [ZeroCast B p] [PerfectRing B p]

/-- Inverse Frobenius iterate. -/
def back (x : Pair p D n A) (L : Lat p n A) : Lat p n A :=
  Lat.gauge x.T (L.map (pfrobPow A p (-(D:ℤ))))

def N (x : Pair p D n A) : Lat p n A := x.back x.M

/-- Margin conditions of hs:insert. -/
structure Margin (x : Pair p D n A) (b : ℕ) : Prop where
  pos : 0 < b
  first : x.M ≤ shrinkBy (1 - (b:ℤ)) x.N
  last : shrinkBy ((b:ℤ) - 1) x.N ≤ shrinkBy 1 x.M

/-- L_i = p^{i-b} Q^{-1} M. Helper j is L_{j+1}. -/
def rail (x : Pair p D n A) (b : ℕ) (i : Fin (2*b+1)) : Lat p n A :=
  shrinkBy ((i.val:ℤ) - b) x.N

/-- p^{j-b} Q^{-1} R. -/
def lift (x : Pair p D n A) (j : Fin (2*b)) (R : Lat p n A) : Lat p n A :=
  shrinkBy ((j.val:ℤ) - b) (x.back R)

/-- Incidence graph retains all states R and intersections C. -/
@[ext] structure Graph (x : Pair p D n A) (s : Sig b n) where
  R : s.State → Lat p n A
  R_top : R ⊤ = x.M
  R_bot : R ⊥ = shrinkBy 1 x.M
  R_mono : Monotone R
  R_step (i) : Lat.Down (s.rank i) (R i) (shrinkBy 1 x.M)
  C : s.State → Fin (2*b+1) → Lat p n A
  C_zero (i) : C i 0 = R i
  C_last (i) : C i (Fin.last _) = x.rail b (Fin.last _)
  C_le (i j) : C i j ≤ x.rail b j
  C_step (i) (j : Fin (2*b)) :
    Lat.Down (s.rank (s.go i j)) (C i j.castSucc) (C i j.succ)
  enter (i) (j : Fin (2*b)) : C i j.castSucc ≤ x.lift j (R (s.go i j))

/-- Output including the helper lattice, by definition lifted from output state. -/
def Graph.U {x : Pair p D n A} {s : Sig b n} (g : x.Graph s)
    (i : s.State) (j : Fin (2*b)) : Lat p n A :=
  x.lift j (g.R (s.go i j))

def map (f : A →+* B) (x : Pair p D n A) : Pair p D n B where
  M := x.M.map f
  T := MatUnit.map (Ghost.map f) x.T

/-- Back-translated gauge. -/
def backGauge (x y : Pair p D n A) (g : MatUnit n (Ghost p A)) :=
  y.T * MatUnit.map (Ghost.map (pfrobPow A p (-(D:ℤ)))) g * x.T⁻¹

/-- Change of basis conditions (allow changing zip lift while fixing residual zip). -/
structure Arrow (x y : Pair p D n A) (g : MatUnit n (Ghost p A)) : Prop where
  gauge_M : Lat.gauge g x.M = y.M
  gauge_N : Lat.gauge g x.N = y.N
  congrN : ∀ v ∈ x.N.sub, MatUnit.aut g v - MatUnit.aut (x.backGauge y g) v ∈
    (shrinkBy 1 y.N).sub

variable {x : Pair p D n A} {s : Sig b n}

@[simp]
lemma map_id (x : Pair p D n A) : x.map (RingHom.id _) = x := by
  simp only [map, Lat.map_id, Ghost.map_id]
  rfl

omit [ZeroCast A p] [PerfectRing A p] in
lemma map_comp [ZeroCast C p] [PerfectRing C p] (g : B →+* C) (f : A →+* B)
    (x : Pair p D n A) : x.map (g.comp f) = (x.map f).map g := by
  simp only [map, Lat.map_comp, Ghost.map_comp]
  rfl

section

variable (f : A →+* B)

omit [ZeroCast A p] [PerfectRing A p] in
lemma map_M : x.M.map f = (x.map f).M := rfl

lemma map_back (L) : (x.back L).map f = (x.map f).back (L.map f) := by
  unfold back
  rw [Lat.map_gauge, ← Lat.map_comp, ← Lat.map_comp,
    show f.comp (pfrobPow A p (-(D:ℤ))) = (pfrobPow B p (-(D:ℤ))).comp f from
      RingHom.ext (map_pfrobPow _ _ _)]
  rfl

lemma map_N : x.N.map f = (x.map f).N := map_back _ _

lemma map_rail (j) : (x.rail b j).map f = (x.map f).rail b j := by
  rw [rail, Lat.map_shrink, map_N]; rfl

lemma map_lift (j : Fin (2*b)) (R) :
    (x.lift j R).map f = (x.map f).lift j (R.map f) := by
  rw [lift, Lat.map_shrink, map_back]; rfl

lemma Margin.map (h : x.Margin b) : (x.map f).Margin b :=
  ⟨h.pos,
    by simpa only [Lat.map_shrink,map_N,map_M] using Lat.map_mono f h.first,
    by simpa only [Lat.map_shrink,map_N,map_M] using Lat.map_mono f h.last⟩

def Graph.map (g : x.Graph s) : (x.map f).Graph s where
  R i := (g.R i).map f
  R_top := by rw [g.R_top,map_M]
  R_bot := by rw [g.R_bot,Lat.map_shrink,map_M]
  R_mono := (Lat.map_mono f).comp g.R_mono
  R_step i := by rw [← map_M, ← Lat.map_shrink]; exact (g.R_step i).map f
  C i j := (g.C i j).map f
  C_zero i := by rw [g.C_zero]
  C_last i := by rw [g.C_last,map_rail]
  C_le i j := by rw [← map_rail]; exact Lat.map_mono f (g.C_le ..)
  C_step i j := (g.C_step i j).map f
  enter i j := by rw [← map_lift]; exact Lat.map_mono f (g.enter ..)

lemma Graph.map_U (g : x.Graph s) (i j) :
    (g.U i j).map f = (g.map f).U i j := map_lift ..

end

lemma back_shrink (i) (L) : x.back (shrinkBy i L) = shrinkBy i (x.back L) := by
  rw [back, Lat.map_shrink, (Lat.shrinkHom_gauge _).shrink]
  rfl

lemma lift_floor (j : Fin (2*b)) :
    x.lift j (shrinkBy 1 x.M) = x.rail b j.succ := by
  rw [lift, back_shrink, ← shrinkBy_add, rail, N]
  congr 1
  simp; omega

lemma Graph.U_step (g : x.Graph s) (i j) :
    Lat.Down (s.rank (s.go i j)) (g.U i j) (x.rail b j.succ) := by
  rw [Graph.U, ← lift_floor, lift, lift, Lat.shrink_def, Lat.shrink_def]
  exact (((g.R_step _).map _).gauge _).transport _

/-- All intersections recovered on the nose modulo helper. Over fields this
characterizes nonvanishing of comparator determinants. -/
def Graph.Full (g : x.Graph s) : Prop :=
  ∀ i (j : Fin (2*b)), (g.U i j).sub = (g.C i j.castSucc).sub ⊔ (x.rail b j.succ).sub

/-- Signature criterion at field points. -/
def HasSig (x : Pair p D n A) (s : Sig b n) : Prop :=
  ∃ g : x.Graph s, g.Full

end Pair
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse

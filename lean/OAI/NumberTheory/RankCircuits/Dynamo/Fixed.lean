/- Changed for OAI.NumberTheory.EllipticRank: minted iterations. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Path
public import OAI.NumberTheory.RankCircuits.Rich.TupleMint
public import OAI.NumberTheory.RankCircuits.Rich.Arrive
public import OAI.NumberTheory.RankCircuits.Dynamo.Maximum
public import OAI.NumberTheory.RankCircuits.NSA.Solo
public import OAI.NumberTheory.RankCircuits.Flags.Prox

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Arena
variable {I : NSA.Obj} {g : Scale} {A : Arena g} {V : A.Obj}
/-- Weighted uniform contraction and preservation of a box. -/
structure Contracts (F : (I → V.Pt) → I → V.Pt) (b : g.R) (w : I → g.R) : Prop where
  nonneg : 0 ≤ b
  box (X : I → V.Pt) : (∀ i, (X i).box b) → ∀ i, (F X i).box b
  lo i : 1 ≤ w i
  strict (X Y : I → V.Pt) (k) : 0 < k → (∀ i, (X i).d (Y i) ≤ w i * k) →
    ∀ i, (F X i).d (F Y i) < w i * k
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena
set_option synthInstance.maxSize 4096

variable {I : NSA.Obj} [Testable I] [ne : Nonempty I] {g : Scale} {A : Arena g} {V : A.Obj}

open Classical in
/-- Max of a legal residue observable. -/
def peak (f : I → g.R) : g.R :=
  if h : Legal f then f (residue_max f h ne).choose else 0

variable {f : I → g.R}

theorem peak_witness (l : Legal f) : ∃ i, peak f = f i := by
  rw [peak,dite_eq_left l]
  exact ⟨_,rfl⟩

theorem le_peak (l : Legal f) (i) : f i ≤ peak f := by
  rw [peak,dite_eq_left l]
  exact (residue_max f l ne).choose_spec _

theorem peak_eq (l : Legal f) (i : I) (h : ∀ j, f j ≤ f i) : peak f = f i := by
  apply le_antisymm _ (le_peak l i)
  obtain ⟨j,e⟩ := peak_witness l
  rw [e]
  exact h _

@[legal] theorem legal_peak : Legal (peak (g:=g) (I:=I)) := by
  legal_intro P f lf
  obtain ⟨x,lx,h⟩ := (Covered.internal P I ne).max f (by legal)
  rw [show (fun p => peak (f p)) = (fun p => f p (x p)) from
    funext fun p => peak_eq (by legal) _ (h p)]
  legal

variable {F : (I → V.Pt) → I → V.Pt}

open Classical in
/-- Pick legal fixed point if one exists. -/
def frozen (F : (I → V.Pt) → I → V.Pt) : I → V.Pt :=
  if h : ∃ X, Legal X ∧ X = F X then h.choose else fun _ => 0

namespace Contracts

def norm (w : I → g.R) (X Y : I → V.Pt) : g.R :=
  peak fun i => (X i).d (Y i) * (max 1 (w i))⁻¹

@[legal] theorem legal_norm : Legal (norm (I:=I) (V:=V)) := by
  change Legal (fun (w : I → g.R) (X Y : I → V.Pt) =>
    peak fun i => (X i).d (Y i) * Scale.invNZ (max 1 (w i)) (by cash))
  legal

variable {b : g.R} {w : I → g.R}

private def del (w : I → g.R) (X Y : I → V.Pt) (i) :=
  (X i).d (Y i) * Scale.invNZ (max 1 (w i)) (by cash)

theorem eq (h : Contracts F b w) (lw : Legal w) (lF : Legal F)
    {X Y} (lX : Legal X) (lY : Legal Y)
    (n : norm w X Y ≤ norm w (F X) (F Y)) : X = Y := by
  have ub i : (X i).d (Y i) ≤ w i * norm w X Y := by
    have k : Legal (del w X Y) := by unfold del; legal
    have : (X i).d (Y i) * (max 1 (w i))⁻¹ ≤ norm w X Y := le_peak k i
    rw [max_eq_right (h.lo i)] at this
    cash [h.lo i]
  have k : Legal (del w (F X) (F Y)) := by unfold del; legal
  obtain ⟨j,e⟩ := peak_witness k
  change norm w (F X) (F Y) = (F X j).d (F Y j) * (max 1 (w j))⁻¹ at e
  rw [max_eq_right (h.lo j)] at e
  have small : norm w X Y ≤ 0 := by
    by_contra! pos
    cash [h.lo j,h.strict _ _ _ pos ub j]
  funext i
  rw [← Pt.d_eq_zero]
  cash [ub i,h.lo i]

theorem frozen_eq (h : Contracts F b w) (lw : Legal w) (lF : Legal F)
    {X} (l : Legal X) (e : X = F X) : frozen F = X := by
  have ex : ∃ Z, Legal Z ∧ Z = F Z := ⟨_,l,e⟩
  rw [frozen,dite_eq_left ex]
  apply h.eq lw lF ex.choose_spec.1 l
  rw [← e,← ex.choose_spec.2]

private theorem end_iter (h : Contracts F b w) (lw : Legal w) (lF : Legal F)
    (x : ℕˢ → I → V.Pt) (l : Legal x) (e : ∀ n, x (n+1) = F (x n)) :
    x horizonN = F (x horizonN) := by
  let f n := norm w (x n) (F (x n))
  have k : Legal f := by unfold f; legal
  have t : f horizonN ≤ 0 := k.arrive 0 (by
    intro n p
    by_contra! b
    have a : x n = F (x n) :=
      h.eq lw lF (by legal) (by legal) (by unfold f at b; rw [e] at b; exact b)
    have c : F (x (n+1)) = x (n+1) := by rw [e,a.symm,a.symm]
    apply not_lt_of_ge _ p
    obtain ⟨j,q⟩ := peak_witness (f:=del w (x (n+1)) (F (x (n+1)))) (by unfold del; legal)
    change f (n+1) = _ at q
    rw [q,c]; simp [del])
  funext i
  apply (Pt.d_eq_zero _ _).mp
  have k := (le_peak (f:=del w (x horizonN) (F (x horizonN))) (by unfold del; legal) i).trans t
  cash only [k] unfold [del,Scale.invNZ]


variable [A.BoxStock]

/-- Uniform contraction fixed points, in rich families.
Minted input arrays realize an internal recurrence. Iterate very long
and apply the strict descent principle.
-/
theorem family {P : NSA.Obj.{3}} {I : NSA.Obj.{0}} [Testable I] [Nonempty I]
    (F : P → (I → V.Pt) → I → V.Pt)
    (b : g.R) (q : 0 ≤ b)
    (w : P → I → g.R) (lF : Legal F) (lw : Legal w)
    (h : ∀ p, Contracts (F p) b (w p))
    (step : ∀ (J : NSA.Obj.{3}) (u : J → P), IsInternal u → ∀ x : J → I → V.Pt,
      Richly x → Richly (fun j => F (u j) (x j))) :
    Richly (fun p => frozen (F p)) ∧
    ∀ p, frozen (F p) = F p (frozen (F p)) ∧ ∀ i, (frozen (F p) i).box b := by
  let B := {X : V.Pt // X.box b}
  let α := {x : I → B // Legal x}
  have mt : Minted (fun _ : P => α) :=
    ((minted_box (fun _ : Solo => V) (fun _ => b) (by legal) (by legal) (fun _ => q)).tuples
      (fun _ => I) (by legal) (by
        intro i J x k
        refine Richly.subtype (p:=fun _ z => z.box b) (x:=fun j => (x j).1) ?_ (fun j => (x j).2)
        rich)).pull (fun _ => solo)
  obtain ⟨z,hz,_,e⟩ := mt.path (fun _ => ⟨fun _ => ⟨0,Pt.box_zero q⟩,by legal⟩)
    (by rich)
    (fun p _ x y => (fun i => (y.1 i).1) = F p (fun i => (x.1 i).1)) (by
      intro J u a n _ x hx
      let y j := F (u j) (fun i => ((x j).1 i).1)
      have hy : Richly y := step J u a _ (by rich)
      have := hy.legal
      have bx (j i) : (y j i).box b := (h _).box _ (fun i => ((x j).1 i).2) i
      exact ⟨fun j => ⟨fun i => ⟨_,bx j i⟩,by legal⟩,by rich,fun _ => rfl⟩)
  let X p n i := ((z p n).1 i).1
  have l (p) : Legal (X p) := by
    let Z (q : P ×ᵢ fixed ℕ) := z (ifst q) (isnd q)
    have : Legal Z := hz.legal
    have : Legal (z p) := by simpa [Z] using (show Legal (fun n => Z (ipair p n)) by legal)
    unfold X; legal
  have fix (p) := (h p).end_iter (by legal) (by legal) _ (l p) (e p)
  have eq (p) : frozen (F p) = X p horizonN :=
    (h p).frozen_eq (by legal) (by legal) (by have := l p; legal) (fix p)
  simp only [eq]
  have : Richly (fun p => z p horizonN) := by simpa using hz.pull (fun p => ipair p horizonN)
  exact ⟨by unfold X; rich,fun p => ⟨fix p, fun _ => ((z _ _).1 _).2⟩⟩


theorem fixed {I : NSA.Obj.{0}} [Testable I] [Nonempty I]
    {F : (I → V.Pt) → I → V.Pt} {w : I → g.R} (h : Contracts F b w) (lw : Legal w) (lF : Legal F)
    (step : ∀ (J : NSA.Obj.{3}) (x : J → I → V.Pt), Richly x → Richly (fun j => F (x j))) :
    frozen F = F (frozen F) ∧ ∀ i, (frozen F i).box b :=
  (family (fun _ : Probe.solo => F) b h.nonneg (fun _ => w)
    (by legal) (by legal) (fun _ => h) (fun _ _ _ => step _)).2 (std .unit)

end Contracts
end OAI.NumberTheory.RankCircuits.Dynamo

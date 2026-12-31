module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData.Surplus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Immersion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds

/-!
# Deletion on the standard stages: chart immersion criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard


open Sites Record.Chart Shadow PrimeSpectrum CategoryTheory

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P}
  {E : Nat.Primes → Type}

namespace StageData

variable {D : StageData E A d} {S T : Retained}

/-- A gate for deletion from T down to S ⊆ T (finitely many places).
We use the label T, not S, for the stage where the gate lives. -/
structure Door (S T : Retained) (x : (D.stage T).Chart) : Prop where
  pos : ∀ p ∈ T \ S, ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q →
    ↑δ ≤ D.sc.depth q (D.read T x)
  inv : ∃ g : d.Rˣ, D.read T x = ↑g ∧ D.OK S ↑(g⁻¹)

private theorem top_iff_unit {R : Type} [CommRing R] (r : R) :
    basicOpen r = ⊤ ↔ IsUnit r := by
  simpa [Ideal.span_singleton_eq_top] using
    iSup_basicOpen_eq_top_iff (f := fun _ : Unit => r)

namespace Good
variable (h : D.Good)
include h

theorem principal (i : S ⊆ T) (fin : (T \ S).Finite) {x} (e : Door (D := D) S T x) :
    IsPrincipal ((D.delete i).recordMap.run (D.canonical i)) x := by
  let := (D.del i).toRingHom.toAlgebra
  change IsLocalization.Away x (D.stage S).Chart
  apply IsLocalization.Away.mk
  · obtain ⟨g,k,j⟩ := e.inv
    exact h.isUnit ((D.del_read i _).trans k) j
  · intro s
    obtain ⟨n,y,g⟩ := h.clear i fin x e.pos s
    exact ⟨n,y,(mul_comm ..).trans g.symm⟩
  · intro a b g
    exact ⟨0,congrArg _ (D.del_injective i g)⟩

theorem immersion (i : S ⊆ T) (fin : (T \ S).Finite) {x} (e : Door (D := D) S T x)
    (U : (D.stage T).stack.Patch)
    (hx : U.on (D.stage T).origin = basicOpen x) :
    Immersion (D.delete i).recordMap (D.canonical i) (fun y => U.on y = ⊤) := by
  let f := ((D.delete i).recordMap.run (D.canonical i)).unop
  have principal : IsPrincipal f.op x := h.principal i fin e
  refine ⟨Function.bijective_id,?_,?_,fun g u => (U.map g).symm.trans (by rw [u,preimage_top])⟩
  · intro _ a b e
    have := principal.epi
    apply Quiver.Hom.unop_inj
    exact (cancel_epi f).mp (congrArg Quiver.Hom.unop e)
  intro y
  rw [← U.map (toChart y),base_toChart]
  erw [hx]
  rw [preimage_basicOpen,top_iff_unit]
  constructor
  · intro u
    obtain ⟨g,c⟩ := principal.exists_lift (pt y).unop u
    exact ⟨g.op,congrArg Quiver.Hom.op c⟩
  · rintro ⟨g,c⟩
    rw [← c]
    exact principal.map_unit.map (coeff g)

end Good

end StageData

namespace Circles
variable (c : Circles A) (R : G.Region)

def part (S : Retained) : Set R.ground.Pt := {x | ∃ p ∈ S, c.over p (A.inc x.val)}

/-- Points on finite circles are exactly those in a given region. -/
structure Total : Prop where
  covers (x : R.ground.Pt) : ∃ p, c.over p (A.inc x.val)
  lift {x p} : c.over p x → ∃ y : R.ground.Pt, A.inc y.val = x
  unique {x p q} : c.over p x → c.over q x → p = q
  openFiber (p) : IsOpen {x : R.ground.Pt | c.over p (A.inc x.val)}
  compactFiber (p) : IsCompact {x : R.ground.Pt | c.over p (A.inc x.val)}

theorem part_eq (S) : c.part R S = ⋃ p ∈ S, {x : R.ground.Pt | c.over p (A.inc x.val)} := by
  ext; simp [part]

namespace Total
variable {c R} (h : c.Total R)
include h

theorem openPart (S) : IsOpen (c.part R S) := by
  rw [part_eq]
  exact isOpen_biUnion fun _ _ => h.openFiber _

theorem compactPart {S} (fin : S.Finite) : IsCompact (c.part R S) := by
  rw [part_eq]
  exact fin.isCompact_biUnion fun _ _ => h.compactFiber _

end Total
end Circles

namespace StageData

variable {D : StageData E A d} {S T : Retained}
open scoped Cardinal

/-- Promote a single-row gate. -/
theorem Good.fresh (h : D.Good) {i : P.I} {g : d.Rˣ}
    (ok : D.OK S ↑g) (mem : ↑g ∈ d.onWord {i})
    (X : Set P.I) (small : #X < P.κ) :
    ∃ j ∉ X, ∃ x ∈ (D.stage S).word {j}, ∃ g' : d.Rˣ,
      D.read S x = ↑g' ∧
      (∀ p, D.sc.depth p ↑g' = D.sc.depth p ↑g) ∧
      ∀ p, D.sc.depth p ↑(g'⁻¹) = D.sc.depth p ↑(g⁻¹) := by
  obtain ⟨_,t⟩ := h.tracks ok mem
  obtain ⟨m,hj,o⟩ := Stage.fresh_observable t.bg X small
  exact ⟨_,hj,o.chart,o.chart_mem,Units.map (d.move m).toMonoidHom g,
    congrArg (d.move m) t.origin,
    fun p => (D.sc.pres_move m).depth p ok.rat,
    fun p => (D.sc.pres_move m).depth p ((D.sc.unit g).rat ok.rat)⟩

variable {R : G.Region}

theorem okOfStrict (c : D.circles.Total R) {y} (h : (D.sc.restrict R).Strict y) :
    D.OK S y := by
  have i {p q} (k : D.circles.over p q) : 0 ≤ D.sc.depth q y := by
    obtain ⟨_,rfl⟩ := c.lift k
    exact h.ok _
  exact ⟨h.rat,fun _ => i,fun _ _ => ⟨0,fun _ k => by rw [EReal.coe_zero]; exact i k⟩⟩

theorem door_of_local (c : D.circles.Total R)
    {g : d.Rˣ} {x} (e : D.read T x = ↑g) {a b : ℝ} (pos : 0 < a)
    (gate : (D.sc.restrict R).LocalDepth (D.circles.part R (T \ S)) (D.circles.part R (T \ S)) a b g) :
    Door S T x := by
  refine ⟨fun p hp => ⟨a,pos,fun q hq => ?_⟩,g,e,?_,?_,?_⟩
  · obtain ⟨u,rfl⟩ := c.lift hq
    rw [e]
    exact gate.1 u ⟨p,hp,hq⟩
  · exact (D.sc.unit g).rat (e ▸ (D.ok T x).rat)
  · intro p q hp hq
    obtain ⟨u,rfl⟩ := c.lift hq
    refine gate.2.2 u ?_
    rintro ⟨u,⟨p',hp',hq'⟩,rfl⟩
    exact hp'.2 (c.unique hq hq' ▸ hp)
  · refine fun _ _ => ⟨-b,fun q k => ?_⟩
    obtain ⟨u,rfl⟩ := c.lift k
    rw [EReal.coe_neg]
    exact gate.2.1 u

theorem Good.fresh_local (h : D.Good) [(D.sc.restrict R).Gates d]
    (c : D.circles.Total R) {F U : Set R.ground.Pt} {a b : ℝ}
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) (ha : 0 < a) (hab : a < b)
    (X : Set P.I) (small : #X < P.κ) :
    ∃ j ∉ X, ∃ x ∈ (D.stage S).word {j}, ∃ g : d.Rˣ,
      D.read S x = ↑g ∧ (D.sc.restrict R).LocalDepth F U a b g := by
  obtain ⟨i,g,mem,r,k⟩ := (D.sc.restrict R).localGate hF hU hFU ha hab
  obtain ⟨j,hj,x,hx,g',e,e₁,e₂⟩ := h.fresh (okOfStrict (S := S) c r) mem X small
  refine ⟨j,hj,x,hx,g',e,?_⟩
  simpa only [Scores.LocalDepth,Scores.restrict,e₁,e₂] using k

theorem Good.fresh_door (h : D.Good) [(D.sc.restrict R).Gates d] (c : D.circles.Total R)
    (fin : (T \ S).Finite)
    (X : Set P.I) (small : #X < P.κ) :
    ∃ j ∉ X, ∃ x ∈ (D.stage T).word {j}, Door S T x := by
  obtain ⟨j,hj,x,hx,_,e,g⟩ := h.fresh_local (S := T) c (c.compactPart fin) (c.openPart _)
    (Set.Subset.refl _) one_pos one_lt_two X small
  exact ⟨j,hj,x,hx,door_of_local c e one_pos g⟩

theorem Good.door (h : D.Good) [(D.sc.restrict R).Gates d] (c : D.circles.Total R)
    (fin : (T \ S).Finite) : ∃ x, Door (D := D) S T x := by
  obtain ⟨_,_,x,_,g⟩ := h.fresh_door c fin ∅ (by simpa using lt_of_le_of_lt zero_le P.large)
  exact ⟨x,g⟩

end StageData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

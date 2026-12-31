module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Symbol

/-! Symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.FundamentalCurve.Forms.IsSymbol OAI.NumberTheory.Langlands.FundamentalCurve.Retune.isSymbol_spec

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
open Filter
variable (d : Deco (e.al R))

def phiIso (i : R ≅ S) : Phi R ≃ₗ[ℚ] Phi S where
  toLinearMap := Phi.map i.hom
  invFun := Phi.map i.inv
  left_inv x := (Phi.map_comp ..).symm.trans (by rw [i.hom_inv_id,Phi.map_id])
  right_inv x := (Phi.map_comp ..).symm.trans (by rw [i.inv_hom_id,Phi.map_id])

def pb : Phi (e.deco d).Pb ≃ₗ[ℚ] Phi d.Pb :=
  (t.pi _).trans (phiIso (e.pbIso d))

lemma pi_inc (x) :
    t.pi R (Phi.map (e.deco d).inc x) = Phi.map d.inc (t.pb d x) := by
  rw [t.map,← e.pbIso_over, Phi.map_comp]
  rfl

lemma inPb (x) :
    x ∈ LinearMap.range (Phi.map (e.deco d).inc) ↔
      t.pi R x ∈ LinearMap.range (Phi.map d.inc) := by
  simp only [LinearMap.mem_range]
  refine ex_of (t.pb d).surjective fun y => ?_
  rw [← t.pi_inc]
  exact (t.pi R).injective.eq_iff.symm

lemma isSymbol (x) :
    IsSymbol (e.deco d) x ↔ IsSymbol d (fun n => t.pi R (x n)) := by
  rw [isSymbol_spec,isSymbol_spec]
  refine and_congr (forall_congr' fun _ => t.inPb ..) (and_congr ?_ ?_)
  · exact t.prices_bi.rel_exists fun _ _ h =>
      and_congr (h.valid d) (forall_congr' fun _ => h.pays ..)
  · refine t.prices_bi.rel_exists fun _ _ h =>
      and_congr (h.valid d) (forall_congr' fun _ => forall_congr' fun _ =>
        eventually_congr (Eventually.of_forall fun _ => ?_))
    rw [← map_sub]
    exact h.pays ..

def symbol : Symbol (e.deco d) ≃ₗ[ℚ] Symbol d where
  toFun x := .mk _ ((t.isSymbol ..).mp x.isSymbol)
  map_add' _ _ := Symbol.ext _ _ fun _ => map_add ..
  map_smul' _ _ := Symbol.ext _ _ fun _ => map_smul ..
  invFun x := .mk (fun n => (t.pi R).symm (x n)) (by
    rw [t.isSymbol]
    simp only [LinearEquiv.apply_symm_apply]
    exact x.isSymbol)
  left_inv _ := Symbol.ext _ _ fun _ => (t.pi R).symm_apply_apply _
  right_inv _ := Symbol.ext _ _ fun _ => (t.pi R).apply_symm_apply _

lemma symbol_coe (x n) : t.symbol d x n = t.pi R (x n) := rfl

lemma symbol_i (x) :
    t.symbol d (Symbol.i x) = sign neg (Symbol.i (t.symbol d x)) := by
  apply Symbol.ext; intro n
  rw [t.symbol_coe, Symbol.i_apply, t.i]
  cases neg <;> rfl

variable {d} {d' : Deco (e.al S)} {f : R ⟶ S}

lemma symbol_map (h : (e.deco d).Hom (e.deco d') f) (x) :
    t.symbol d' (Symbol.map h x) = Symbol.map (e.deco_hom.mp h) (t.symbol d x) :=
  Symbol.ext _ _ fun _ => t.map ..

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune

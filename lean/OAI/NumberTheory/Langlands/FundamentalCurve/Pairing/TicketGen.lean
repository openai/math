module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ticket
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Actual

/-! # Raw lifts give generators -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Analysis.Langlands
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}

namespace Panel
variable {B} {F : Panel K b B} {d : Deco B}
    (h : F.HasSimple d) (f : K.A b ⟶ d.Pb) (hf : f ≫ d.inc = F.cut)

include hf in
theorem down_pb (p) : Phi.map d.inc (Phi.map f (K.total b p)) = F.cutPoint p := by
  rw [← Phi.map_comp, hf]
  rfl

namespace HasSimple

/-- Regard raw points as still. -/
def writeStill (h : F.HasSimple d) (f : K.A b ⟶ d.Pb) (hf : f ≫ d.inc = F.cut) :
    K.Raw b →ₗ[ℚ] d.Still :=
  ((Phi.map f).comp (K.total b)).codRestrict _ fun p => by
    rw [LinearMap.comp_apply, Deco.mem_Still, down_pb f hf]
    exact h p

theorem still_writeStill (p) :
    d.still (h.writeStill f hf p) = Symbol.realize (h.write p) :=
  congrArg Symbol.realize (Symbol.ext _ _ fun _ => down_pb f hf p)

theorem stillQ_writeStill (x) :
    d.stillQ (Square.map (h.writeStill f hf) x) =
      h.inscribe Symbol.realize x := by
  induction x using Square.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | mul => rw [Square.map_mul, Deco.stillQ_mul, inscribe_mul, still_writeStill, still_writeStill]

end HasSimple
end Panel

variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable {U : Setup D P} {X : D.Test} {F : Panel K b X.base.unop}

theorem Writes.row (r : Reach U.ord X (U.dec X)) (h : F.HasSimple (U.dec X))
    (f : K.A b ⟶ (U.dec X).Pb) (hf : f ≫ (U.dec X).inc = F.cut)
    {s x p e E} (hw : Writes U.ord X F s x p e E) :
    U.Row X s p e (Square.map (h.writeStill f hf) x) (r.eval s E) := by
  obtain ⟨a,ha,ht⟩ := hw
  refine ⟨r s,_,_,ha.map _ f (fun _ => rfl), ht, ?_⟩
  change _ = _ - r.eval s (_ - E)
  rw [map_sub, Reach.eval_inc, ← trop_comp, ← Category.assoc, hf, sub_sub_cancel]

variable [Lattice P]

theorem Ticket.gen {t p δ} (hx : Ticket U X F t p δ) : U.Gen X t p δ := by
  obtain ⟨pb,h,x,z,hx,hz,ht,rfl⟩ := hx
  let f : K.A b ⟶ (U.dec X).Pb :=
    CommAlgCat.ofHom (F.cut.hom.codRestrict (U.dec X).pb (fun _ => pb _))
  have hf : f ≫ (U.dec X).inc = F.cut := by ext; rfl
  obtain ⟨r,s,ρ,ε,hρ,fit,hε,lim,w⟩ := hx
  refine ⟨s,fun i => Square.map (h.writeStill f hf) (x i),z,
    ⟨(w 0).choose_spec.1.fit,hz,ρ,hρ,fit,ε,hε,lim,?_⟩, ?_, rfl⟩
  · intro i
    obtain ⟨E,hw,he⟩ := w i
    rw [←he]
    exact hw.row r h f hf
  · rw [← ht]
    exact congrArg (U.dec X).tsq (funext fun i => h.stillQ_writeStill f hf (x i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

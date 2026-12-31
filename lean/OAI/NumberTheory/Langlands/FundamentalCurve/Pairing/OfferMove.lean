module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Sketch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagMap

/-! # Moving raw lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)

variable {U X F m} {p : P} {x : ℕ → K.TRaw b} {z : (U.dec X).DSeq}

theorem Sketch.offer {t} {r : Reach U.ord X (U.dec X)} (h : Sketch F m r t p x z) :
    Offer U X F x p z := by
  obtain ⟨s,ρ,ε,hρ,fρ,he,ht,_,hz⟩ := h
  exact ⟨r,s,ρ,ε,hρ,fρ,he,ht,hz⟩

variable {r : Shift K K b b}

theorem Offer.move (h : Offer U X F x p z)
    (f : X ⟶ X) (hf : F.Maps F r (baseMap f).unop) :
    Offer U X F (fun i => r.pullTRaw (x i)) p ((U.family.hom f).dSeq z) := by
  obtain ⟨a,s,ρ,ε,hρ,fρ,he,ht,hz⟩ := h
  refine ⟨a,s,ρ,ε,hρ,fρ,he,ht,fun i => ?_⟩
  obtain ⟨_,w,hE⟩ := hz i
  refine ⟨_, w.map hf (TestMap.pull U.ord f s), ?_⟩
  rw [Deco.Hom.dSeq_apply, a.eval_map a (U.family.hom f), hE]

namespace Panel.HasSimple

open Analysis.Langlands

variable [HaveOmega k] {B : CommAlgCat.{0} k} {d : Deco B} {F : Panel K b B}

theorem inscribe_move (s : F.HasSimple d) {g} (hg : d.Hom d g) (a : F.Maps F r g)
    (t : K.TRaw b) :
    s.inscribe Symbol.realize (r.pullTRaw t) =
      Square.map (hg.omap.restrictScalars ℝ) (s.inscribe Symbol.realize t) := by
  have write (p) : s.write (r.pullRaw p) = Symbol.map hg (s.write p) :=
    Symbol.ext _ _ (fun _ => (a.cutPoint p).symm)
  induction t using Square.induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | mul =>
    simp only [inscribe_mul, Square.map_mul, Shift.pullTRaw_mul,
      LinearMap.restrictScalars_apply, hg.omap_symbol, write]

end Panel.HasSimple

variable [HaveOmega k]

theorem Offer.ticket (h : Offer U X F x p z)
    (s : F.HasSimple (U.dec X)) (pb : ∀ y, y ∈ (U.dec X).pb)
    (f : X ⟶ X) (hf : F.Maps F r (baseMap f).unop)
    (o : (U.dec X).DOk ((U.family.hom f).dSeq z)) :
    Ticket U X F ((U.family.hom f).tmap
      ((U.dec X).tsq (fun i => s.inscribe Symbol.realize (x i)))) p
      ((U.dec X).dsym ((U.family.hom f).dSeq z)) := by
  refine ⟨pb, s, _, _, h.move f hf, o, ?_, rfl⟩
  simp only [Deco.Hom.tmap_tsq, s.inscribe_move (U.family.hom f) hf]

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

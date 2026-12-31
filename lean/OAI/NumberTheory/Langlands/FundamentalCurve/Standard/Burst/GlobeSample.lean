module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Chamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Monitor.Sample

/-!
# Measurements pass to chambers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites Apiary Radio Shape

variable {k : Type} [Field k]

open Monitor Forms Via

variable [Points k] [HaveOmega k]
    {D : Radio.Clock k} {S : Type} [Fintype S] [DecidableEq S] {P : Sheet D.floor S}
    {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev ear (D : Radio.Clock k) (U : Deco.Family D.site) (B : FrameLaw D.floor ι) :=
  Sample D.deck U B

theorem globe_sample {U : Deco.Family D.site} {B : SheetBundle P ι} {c d}
    (s : ear D U B.flat c d) (h : U.Exact) :
    ear (chamber P) (U.restrict (down (pane P))) (globe B) c d := by
  let A := B.pull D.deck.incl
  obtain ⟨V,r,v,rfl,rfl⟩ := s
  obtain rfl : V = A.flat := v.forget.symm
  refine transfer r (LinearEquiv.ofBijective _ (solos_bijective U A h))
    (solos_small U A) (shell B) ?_
  intro t X Y f hf x
  let p := down (pane P)
  let g := (decode P).map f
  obtain ⟨a,e⟩ := v.pull (X := p.obj X) (Y := p.obj Y) t ((down P).map g) hf x
  refine ⟨a,?_⟩
  change warp _ (pick ι X) (look (p.obj X) _) = warp _ _ (warp _ (pick ι Y) _)
  rw [e]
  refine warp.sq _ _ _ _ (by simp; rfl) (fun z => ?_) _
  rw [op_id,spaceMap_id,ContinuousMap.id_apply]
  exact (pickMap B).natural g z

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

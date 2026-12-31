module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender

/-!
# A stationary single-angle mission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mission

open scoped Ac
open Filter WireSys

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {W : WireSys B.N}

variable (e : W.Emb o.sys) (t : Terrain l y)

def stationary : Mission W o l y where
  I := Unit
  U := ⟨pure ()⟩
  terrain _ := t
  crossing := .strictly (fun _ => e)

lemma valid_stationary : (stationary e t).Valid where
  toRaw := Junction.strictly_raw ..
  close := by
    intro X p x y h d
    change x = fun _ => e p at h
    subst x
    change Tendsto (fun i : Unit => dist (e p) (y i)) (pure ()) _ at d
    have a := tendsto_nhds_unique d (tendsto_pure_nhds _ _)
    exact funext fun | () => (dist_eq_zero.mp a.symm).symm

lemma lift_stationary {X} (x : W.pred X) :
    (stationary e t).crossing.lift x = fun _ => e x :=
  (valid_stationary e t).lift_rel x

lemma tender_stationary [VelocityKit.{0}] (w n x) :
    (stationary e t).tender w n x ↔ Terrain.tender o t w n (e x) := by
  unfold tender Query.after lift
  rw [lift_stationary]
  exact eventually_pure

end OAI.NumberTheory.Langlands.LatticeModifications.Mission

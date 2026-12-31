module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.DRaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Locally
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Cost

/-! D-symbol comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open Deco
variable (e : Retag k l) {R S : CommAlgCat.{0} k}
  (d : Deco (e.al R)) {d' : Deco (e.al S)} {f : R ⟶ S}

lemma dPays (x r) :
    (e.deco d).DPays x r ↔ d.DPays (fun i => e.merTropic d (x i)) r := by
  unfold DPays
  refine e.cost.exists_congr fun c => and_congr (e.cost_valid c d) (forall_congr' fun i => ?_)
  rw [← e.merTropic_abs]
  exact e.covers_mer' ..

def dMatchTrop : MatchTrop (e.deco d) d where
  map := e.merTropic d
  pays := dPays ..

def matchD : Match (dRaw k) (dRaw l) e.read (e.visit _) where
  change X := (dMatchTrop e X.data).change
  natural {X Y} f x :=
    let h := arrow_hom (e.read.map f)
    (dMatchTrop e X.data).natural (dMatchTrop e Y.data) h (e.deco_hom.mp h)
      (e.merTropic_map h) x
  null := (map_eq_zero_iff _ (MatchTrop.change _).injective).symm

def transposeD : (e.deco d).DSym ≃ₗ[ℝ] d.DSym :=
  (matchD e).equiv (booth d)

lemma transposeD_drep (x) :
    transposeD e d ((e.deco d).drep x) = d.drep ((dMatchTrop e d).change x) :=
  (matchD e).equiv_π (booth d) x

lemma transposeD_dsym (x) :
    transposeD e d ((e.deco d).dsym x) = d.dsym (fun i => e.merTropic d (x i)) := by
  rw [dsym, transposeD_drep, MatchTrop.change_draw]
  rfl

lemma dOk (x) :
    (e.deco d).DOk x ↔ d.DOk (fun i => e.merTropic d (x i)) :=
  (dMatchTrop e d).ok

variable {d} in
lemma transposeD_natural (h : (e.deco d).Hom (e.deco d') f) (x) :
    transposeD e d' (h.dmap x) = (e.deco_hom.mp h).dmap (transposeD e d x) :=
  ((matchD e).res_equiv (step h) x).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune

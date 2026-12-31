module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Thaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Shard
public import OAI.NumberTheory.Langlands.AG.ECy.Push

/-!
# Landing on a crystal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

variable {X}

private lemma skim_cart (w : Floe X) :
    IsPullback w.bare (𝟙 _) (snowProj X) w.skim := by
  refine isPullback_of_app (by rw [Category.id_comp]) (fun _ _ _ _ h => h) ?_
  intro A y z e
  refine ⟨z,w.airIso.unique_app (fun p => ?_) e.symm,rfl⟩
  exact z.property p

open ECy

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable [ChartDimAPI R.k] [ECyAPI R.k]

variable {w : Floe X} {b : Bridge X} {t : b.deck.special.gd.Pixel} {θ : high X} {z : tide X}

abbrev sliver (t : b.deck.special.gd.Pixel) (θ : high X) :=
  part (grain b t) (X.farm.deposit _ θ)

omit [Orientation R.k] in
private lemma Crystal.drop (a : Crystal b w t) (c : ECy t.space (width X)) :
    pull w.bare (push t.inc c) = pull w.skim (push (grain b t) c) := by
  let pb := pb.isPullback t.inc w.bare
  have proper : PQPProper t.inc := w.cube.red_proper t.closed
  erw [pull_push proper w.bare_open.etale pb]
  exact (pull_push a.pure w.skim_open.etale
    (by
      have h := pb.paste_vert (skim_cart w)
      rw [Category.comp_id] at h
      exact h) c).symm

lemma Crystal.deposit (a : Crystal b w t) (θ : high X) :
    push (grain b t) (sliver t θ) =
    clip (Set.range (ptMap (grain b t))) (X.farm.deposit _ θ) := by
  classical
  refine ext_coeff w.sp w.dimSp fun x hx => ?_
  rw [coeff_clip w.sp w.dimSp _ _ _ hx]
  split_ifs with h
  · exact push_part w.sp a.charted a.close w.dimSp _ x h hx
  · exact coeff_push_of_notMem w.sp a.charted a.pure w.dimSp a.dim hx h _

variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]

lemma Crystal.landing (a : Crystal b w t) (m : Match w θ z)
    (k : X.farm.Fertile (S.dim+S.dim)) :
    b.deck.Landing z t (sliver t θ) := by
  intro x mem hx
  obtain ⟨q,rfl⟩ := w.bare_range.ge (a.at_top mem hx)
  have hq := (w.cooled.hasDim_etale w.cube w.bare_open.etale _).mp hx
  have inRange : ptMap w.skim q ∈ Set.range (ptMap (grain b t)) := by
    obtain ⟨x,e⟩ := t.range.ge mem
    refine ⟨x,?_⟩
    erw [grain,Floe.skim,ptMap_comp,e,ptMap_comp w.bare]
    rfl
  have d := (w.cooled.hasDim_etale w.sp w.skim_open.etale _).mpr hq
  obtain ⟨r,r0,e⟩ := coeff_pull w.cube w.cooled w.bare_open.etale w.size_ice q hq
  obtain ⟨_,_,g⟩ := coeff_pull w.sp w.cooled w.skim_open.etale w.dimSp q hq
  apply mul_left_cancel₀ r0.ne'
  erw [← e,← e,m.pour b k,a.drop,g,g,sliver,
    push_part w.sp a.charted a.close w.dimSp _ _ inRange d]

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

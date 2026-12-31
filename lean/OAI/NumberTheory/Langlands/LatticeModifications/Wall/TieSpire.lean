module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Neck
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect

/-!
# Production of the neck
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
variable {M : Model O T}

lemma Orchard.apartCoast {n : ℕ} {b : Fin n → Badge S R.home} {l} (o : Orchard b l) :
    Pairwise (fun i j => (b i).coast.Apart (b j).coast) := by
  intro i j ne g e
  rw [← Badge.coast_smul] at e
  obtain ⟨a,h,q⟩ := Badge.exists_act (b := g • b i) (b' := b j) e
  have stable : (S.gd l).Stable ((b i).canopy l) := (S.gd l).stable_hull _
  have arc := stable (bpt ((ptIso _).hom ≫ ofPoint ((g • b i).arrow a h l)))
  rw [← bpt_comp,← bpt_comp,Category.assoc,Category.assoc,ofPoint_comp,ofPoint_comp,
    Badge.tgt_arrow,q] at arc
  exact Set.disjoint_left.mp (o.apart ne) (arc.mp ((S.gd l).mem_hull_singleton _))
    ((S.gd l).mem_hull_singleton _)

lemma spireDim [AirAPI S] [ClimateAPI S] [DeltaAPI R.toGround] [LandAPI S] (m : M.Nice)
    (N : Precision S) : DimLE M.special.space (S.overhead O.level + S.dim) := by
  rw [O.overhead_eq]
  exact m.climate.dim_sp (m.noble.pure_dim (m.layer.fleet_ready T N).toClean m.layer.habit.pure)
public theorem neck (S : Shape R) [LiftAPI R.toGround]
    [AirAPI S] [ClimateAPI S] [DeltaAPI R.toGround] [LandAPI S]
    [ChartedAPI R.k] [EndsAPI S] [MatteAPI S] [LoomAPI S]
    (plain : ∀ l, (Layer.plain S l).Valid) : NeckAPI S where
  plain := plain
  weave {O} {T} {M} {N} _ vw nice loose pos day _ _ _ _ _ _ _ v := by
    let : NeZero O.level := ⟨pos.ne'⟩
    obtain ⟨r,dim,e⟩ := EndsAPI.choose M.farm day.chart (spireDim nice N)
    obtain ⟨a,w,h,Z,_,ok,sh⟩ :=
      MatteAPI.weave nice.climate day (nice.controls loose) r v
    obtain ⟨n,b,o,roots⟩ := h.orchard e
    obtain ⟨t,tp,speak⟩ :=
      h.speaker vw pos nice.charted (plain _).charted o roots
    refine ⟨⟨w.toBean,n,_,t⟩,
      ⟨h.toInspects,h.dimension.trans dim,o.apartCoast,tp,speak⟩, ?_⟩
    have ex : ∃ Y, (fleet O T N).Aloft Y ∧
        ∃ g : Y.space ⟶ M.space, g ≫ M.map = Y.map ∧ w.Shines g :=
      ⟨_,ok,Z.map,rfl,sh⟩
    obtain ⟨Y,y,g,e,sh⟩ := ex
    obtain ⟨P,rfl,m,lo⟩ := nice.layer.model y
    obtain ⟨equiv,f,rfl,self⟩ :=
      m.toValid.exists_map nice.toValid (f := .refl O) rfl e
    have u : f.layer.e = 1 := by rw [self]; rfl
    exact ⟨P,m,lo,f,u,self,equiv,h.paint m.climate.clear (f.farmMap equiv) u sh⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

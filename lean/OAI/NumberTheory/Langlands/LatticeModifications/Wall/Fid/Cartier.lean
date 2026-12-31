module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Legend
public import OAI.NumberTheory.Langlands.AG.ChowBuild
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
import OAI.NumberTheory.Langlands.AG.ECy.Cap
import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleCycle
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.EulerOn

/-!
Reading the Cartier cuts in Fiducial calibration.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open AG _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k] [CycleAPI k]
  {X Y : Space k} {n : ℤ}

omit [Orientation k] in
lemma annotations [ChartNormalization k] (hx : Charted X) (hd : DimLE X n) :
    Annotations X n where
  chart {U u} hu := by
    have := hu.domain.good
    have du := hu.dimLE hx hd
    refine ⟨du, fun z => ?_, fun x h => ⟨(hu.hasDim hx x).mpr h,?_⟩⟩
    · obtain ⟨c,hc,e⟩ := Cy.classMap_surj (ECy.eval_grade u z)
      exact ⟨c, ⟨hc,e⟩, fun _ h => Cy.classMap_inj
        (fun y _ => du.iDim_le y) h.1 hc (h.2.trans e.symm)⟩
    · obtain ⟨r,pos,eq⟩ := ECy.coeff_eval hx hd hu x h
      refine ⟨r,pos,fun z c hc e => ?_⟩
      rw [← ChartNormalization.coeff_class hu.domain du x h hc, e, eq]
  coefficients a := by
    obtain ⟨z,h⟩ := ECy.exists_coeff hx hd a
    exact ⟨z,h,fun _ e => ECy.ext_coeff hx hd fun x d => (e x d).trans (h x d).symm⟩
  clip z s := ECy.coeff_clip hx hd s z

variable [FlatAPI k] [TotalChowAPI k] [CarrierAPI k]

lemma section_lines (hx : Charted X) (hy : Charted Y) (i : Y ⟶ X) : Lines i where
  push hi _ _ _ _ _ hu sq := by
    have hv := hu.base hi.rep sq
    exact ⟨hv,(hi.base sq).bproper hv.charted hu.charted,ECy.eval_push hi hu sq⟩
  closed hi := .of_closedImm hy hx hi
  ext hi hd _ _ h :=
    ECy.ext_above hx hy (PQPProper.of_closedImm hy hx hi).rep hd (by
      intro U V _ u v j hu sq
      exact h hu sq)
  cut hi {U V} _ {u v j} hu sq {n m} hd hm {_} hl s h := by
    intro t D
    have c := hi.carries
    have p : Carries j D := c.base sq
    have ok : (s.pull u).zeroSet ⊆ D := by rw [QC.Sec.zeroSet_pull]; exact Set.preimage_mono h
    have := locus.good p.closed
    have gp := t.zerosIn_proper (hl.pull u) ok
    refine ⟨hl.pull u,ok,gp.rep.source,‹_›,inferInstance,p.map,t.zerosIn ok,p.map_incl,
      t.zerosIn_incl ok,p.bequiv.proper,gp,p.bequiv.bijective (.id_horiz _),fun z => ?_⟩
    have dg : (eulerAt s i).HasDegree (n-m) := by
      rw [show n-m = (1 : ℕ) by omega]
      exact eulerAt_degree hl s c h
    have rep := (locus.proper p.closed).rep
    rw [ECy.eval_cap hx hy (PQPProper.of_closedImm hy hx hi).rep hd dg hu sq,
      ← Op.base_eval, eulerAt_base hl s c h sq,
      ← Op.post_eval (e := p.map_incl) _ p.bequiv.proper rep,
      eulerAt_map (hl.pull u) _ p ok, eulerOn_of _ ok,
      Op.post_eval _ gp rep]

public theorem legend [ChartNormalization k] [ChartPullFlat k]
    [EtaleModelAPI k] [QPFlatAPI k] : Legend k where
  unit := QC.unit_isLine
  good := PerfectQP.good
  flat hu hv a e :=
    ⟨(hv.domain.bsmooth hu.domain
      (ChartedAPI.etale_of_comp (by rw [e]; exact hv.etale) hu.etale)).flat,
      etPull_flat a,ECy.compat hv hu a e⟩
  ext h := ECy.ext fun _ _ hu => h hu
  pull hf hu _ z := hf.eval_pull hu z
  top := annotations
  lines i hx hy := section_lines hx hy i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

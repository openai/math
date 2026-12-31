module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Nominal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Spread
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Hull.Riser
import OAI.NumberTheory.Langlands.AG.Cup.Shift.JointShift

/-!
# Conservation of charges. Assembly of BrookeAPI
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

open Cup

variable {R : Roster} {S : Shape R}
variable {O : Layer S}

variable {O' : Layer S} {M : Farm O} {N : Farm O'}

private lemma wedge (f : N.Map M) :
    N.special.gdMap.arr ≫ f.layer.sp_equivariant.map.arr =
      f.special.gdMap.arr ≫ M.special.gdMap.arr := by
  have a := N.special.equivariant
  have b := f.layer.sp_equivariant
  have c := f.special.equivariant
  have d := M.special.equivariant
  exact (congrArg GD.Map.arr (a.gd_trans b)).symm.trans
    (((a.trans b).gd_congr (c.trans d) f.special.over.symm).trans
      (congrArg GD.Map.arr (c.gd_trans d)))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [Sound R] [ChartDimAPI R.k]
variable [Gauge R]
variable [ECyAPI R.k] [ChowPointAPI R.k]
variable [MiniEtaleAPI R.k]
variable [Tide R] [ChartPullFlat R.k] [TitheAPI R]
variable [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k] [Cup.API R.k]
variable {P : Payload R.k}

variable [RowsAPI R.k]

omit [Tide R] [ChartPullFlat R.k] [TitheAPI R] [RowsAPI R.k] in
lemma clipped
    {W : M.Skiff P} {V : N.Skiff P}
    (h : W.Valid) (h' : V.Valid) (f : N.Map M) (he : f.layer.e = 1)
    (base : f.map ≫ W.base = V.base ≫ f.layer.map) (view : f.map ≫ W.view = V.view)
    {μ : O.Tax} {ν : O'.Tax} (hv : μ.Valid) (hv' : ν.Valid)
    {β : Op (S.forget f.layer.le)} (hb : S.RiseOp f.layer.le β)
    (hs : Shift μ ν (f.layer.spTether β) 1) : Clipped f W V μ ν := by
  let := h.neZero
  let := h'.neZero

  have hp : f.map ≫ W.pair = V.pair ≫ cross P f.layer.map :=
    (prod.isPullback ..).hom_ext base view
  have e := f.special.over.symm
  obtain ⟨hg,_,hz⟩ := h.holds.travel h'.holds f.layer he hb hp (pb.isPullback ..)
    (pb.lift _ _ e) rfl f.comm
  rw [h.dry_current,h'.dry_current] at hz
  intro ls hl s s' em
  have t : Ticket O.spAct.gd (S.overhead O.level) (D O P) M.special.gd M.special.map ls :=
    ⟨h.fertile.stage,h.fertile.spdim,by rw [hl],h.fertile.port_list ls⟩
  exact (hs.pitch_clip hv hv' f.layer.sp_equivariant.map _ _ f.special.gdMap
    (cart _) (cart _) e (wedge f) t h'.fertile.stage.charted h'.fertile.spdim (sub_d ..)
    hg hz (sp_square f.layer h.layer h'.layer).wide s s' em).trans (one_mul _)

theorem brookeAPI : BrookeAPI R where
  toTitheAPI := inferInstance
  toRiseAPI := riseAPI
  toPierAPI := pierAPI
  skiff h := h.launch
  nominal h _ hy a := nominal h hy a
  clipped := clipped
  preserves h h' f he base view _ _ hv hv' _ hb hs r :=
    spread (h.launch.minted hv) (h'.launch.minted hv') f he
      (clipped h h' f he base view hv hv' hb hs) r

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

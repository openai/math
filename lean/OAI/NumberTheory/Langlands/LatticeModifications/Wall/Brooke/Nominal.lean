module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.PierProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
import OAI.NumberTheory.Langlands.AG.Cup.Shift.JointShift
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Nominal formula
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

lemma cart (X : Special O) : Cart X.gdMap := by
  open Shape Reframe in
    refine isPullback_of_app rfl ?_ ?_
    · intro A a b h s
      apply Arrow.ext s
      exact (Actor.lower_refl _).symm.trans
        ((congrArg Arrow.actor h).trans (Actor.lower_refl _))
    · intro A a x s
      refine ⟨⟨x,a.actor,?_⟩,Arrow.ext s.symm (Actor.lower_refl _),rfl⟩
      rw [← X.equivariant.inputs, ← s]
      exact a.fits

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable {P : Payload R.k}
variable [Sound R] [ChartDimAPI R.k]
variable [Gauge R]
variable [ECyAPI R.k] [ChowPointAPI R.k]
variable [MiniEtaleAPI R.k]

variable {M : Farm O} {W : M.Skiff P} (h : W.Valid)
variable {Y : P.Pier S O.level} (hy : Y.Valid) (a : W.Readout Y)
include h hy

lemma read_push {Z : Space R.k} {u : Z ⟶ O.sp} {v : Z ⟶ Y.space}
    (s : IsPullback u v O.spBase Y.base)
    (g : M.special.space ⟶ Z)
    (gu : g ≫ u = M.special.map) (gv : g ≫ v = a.map) :
    PQPProper g ∧
      ECy.push g (M.deposit (S.dim + P.dim) W.current) =
        (Tether.etale O.spBase).app s (D O P) Y.water := by
  let := h.neZero
  have r : Rect u (v ≫ Y.view) := s.paste_vert hy.rect
  let Q := (hull O).product P r
  have hx := hull_size h.layer
  have hq : Q.GoodSize (D O P) := hx.product h.payload _

  have e : g ≫ Q.i = h.hull.i ≫ W.pair := by
    apply (prod.isPullback ..).hom_ext
    · exact show (g ≫ u) ≫ O.spIncl = M.spIncl ≫ W.base by rw [gu,h.cart.w]
    · exact show (g ≫ v) ≫ Y.view = M.spIncl ≫ W.view by rw [gv,a.view]
  obtain ⟨hp,ee⟩ := Hull.push_dry h.full.toGoodSize hq h.proper rfl gu e W.current
  refine ⟨hp,?_⟩
  have d : (hull O).dry _ O.streamWater = ECy.pull O.spBase (rawWater S O.level) :=
    stream_tick h.layer
  rw [← h.dry_current, ee, h.holds.norm, Tether.app_etale, pier_water h.payload hy,
    pull_load h.payload hy.rect r s rfl (Bay.raw ..).charted (sp_charted h.layer)
      (sp_mini h.layer) (Sound.raw_dim ..) (add_d O P), ← d]
  exact Hull.dry_product hx (space_dim h.layer) h.payload r O.streamWater


variable [Tide R] [ChartPullFlat R.k] [TitheAPI R]
variable [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k] [Cup.API R.k]

lemma nominal
    {μ : O.Tax} {ν : Degree (S.gd O.level) (S.overhead O.level)}
    (hv : μ.Valid) (hn : ν.Valid) {c : ℝ}
    (hs : Shift ν μ (.etale O.spBase) c)
    (ls : List (EPicR Y.gd)) (hl : ls.length = S.dim + P.dim)
    (hp : ∀ x ∈ ls, x ∈ port Y.gd) :
    (W.revenue μ).yield (ls.map (EPicR.pull a.actor)) =
      c * ν.cup.app Y.gd Y.base ls Y.water / (S.dim + P.dim).factorial := by
  let := h.neZero
  have py := pier_facts hy h.payload
  have t : Ticket (S.gd O.level) (S.overhead O.level) (D O P) Y.gd Y.base ls :=
    ⟨⟨py.pqp.charted,py.proper,_,hy.cart⟩,py.dim,by rw [hl],hp⟩
  have e : M.special.map ≫ O.spBase = a.map ≫ Y.base := a.base.symm
  have arr : M.special.gdMap.arr ≫ O.spBaseMap.arr = a.actor.arr ≫ Y.actor.arr :=
    (congrArg GD.Map.arr
      (M.special.equivariant.gd_trans O.equivariant_spBase)).symm.trans a.arr.symm
  obtain ⟨hg,hz⟩ := read_push h hy a (pb.isPullback ..) (pb.lift _ _ e) rfl rfl
  rw [(h.launch.minted hv).yield _ (by simpa)]
  exact congrArg (· / _) (hs.pitch hn hv O.spBaseMap Y.actor M.special.gdMap a.actor
    hy.cart (cart _) e arr t h.fertile.stage.charted h.fertile.spdim (sub_d O O P) hg hz)

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

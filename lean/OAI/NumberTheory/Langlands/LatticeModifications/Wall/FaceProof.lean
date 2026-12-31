module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CameoLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Locket.Cameo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.DyeTrim

/-!
# Exchange of the legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

lemma toss_resetWord (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    {a : ℕ} {u v u' v' : List (Step R.n R.E)}
    (l : u = u') (h : v = v')
    (x : Op (bounded R.p R.k R.σ u a).toPt) (c : Corr R.p R.k u' v') :
    resetWord R h (bounded.act (Corr.cast l.symm h.symm c) x) =
      bounded.act c (resetWord R l x) := by
  subst u v; rfl

private lemma same_stamp {k : Type} [Field k]
    {X Y : Space k} {G : GD X} {H : GD Y}
    {a b} {I : GD.Map G H a} {J : GD.Map G H b}
    (e : I.arr = J.arr) (E : EStamp H) : E.pull I = E.pull J := by
  obtain rfl := GD.sameObj e
  cases I; cases J; cases e; rfl

variable {R : Roster}
variable [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ChowCharge R.k]
  [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
  [ChargeAPI R.k] [WK.StackAPI R.k] [Crossing R.p R.k R.n R.E]
  [Locket.CameoLaw R.p R.k R.n R.E]

section
variable {S T : Shape R}
  (D : Locket R.p R.k R.σ R.n)
  {q p : Eon} {lo : q.Valid S D.a} {hi : p.Valid T D.a} {i : R.I}
  (L : lo.Stamp i D.dst D.t D.l D.s) (H : hi.Stamp i D.src D.t D.l D.s)
  {Y : Node R.k} {high : Y.Map (hi.node i Unit)}
  {f} {F : GD.Map Y.gd (S.gd q.l) f}

lemma cameoTip
    {z} {Z : GD.Map Y.gd D.scene z}
    (ze : Z.arr ≫ D.fst.arr = (hi.grounded i high).arr ≫ H.route.arr)
    (zw : Z.arr ≫ D.snd.arr = F.arr ≫ L.route.arr)
    {E : EStamp Y.gd} (stamp : (D.hue.pull Z).Same E)
    (strict : high.Strict) :
    ∃ P : lo.Palm hi i (fun c d => c.g i = d.g i) 0 high F,
      ∀ x : S.Scroll i D.a,
        Node.FacesAll E (P.low.pull (lo.legend i 0 x))
          (high.pull (hi.legend i 0 (bounded.act
            (Corr.cast L.word.symm H.word.symm (Corr.cross _ _ D.pre D.y D.x D.post)) x))) := by
  obtain ⟨P,g,gz,ge,gw⟩ := cameo_palm D L H ze zw
  have gs : g.Strict := by
    have x : (g.trans D.east).Strict := ge.symm ▸ strict.trans H.strict
    rw [Node.Map.Strict, ← D.east_strict]
    rw [Node.Map.Strict] at x
    exact (by ext; simp [Node.Map.trans] : _ = ptMap (g.trans D.east).f ⁻¹' _).trans x
  have same : (D.stamp.pull g.map).Same E := by
    change (D.hue.pull (g.map.trans D.scope.map)).Same E
    rw [same_stamp (I := g.map.trans D.scope.map) gz]
    exact stamp
  refine ⟨P,fun x => ?_⟩
  rw [← L.petal, ← H.petal, ← ge, ← gw,
    toss_resetWord, Node.Map.pull_trans, Node.Map.pull_trans]
  exact (Locket.CameoLaw.faces D (resetWord R L.word x)).pull gs same

end

variable (R)

lemma reelFace [ReelTrim R] (zar : ∀ S : Shape R, Zariski S.auxiliary) :
    ReelFace R where
  face_palm := by
    intro S q p a r lo hi i τ h et em Y high strict f F E payload
    let H : hi.Stamp i _ _ _ _ := ⟨(r.tip i).src h,rfl,rfl,rfl⟩
    have es : q.m + r.dst.buffer = p.m + S.buffer := by
      rw [em]
      have := r.throttle p.m
      unfold Shape.throttle at this
      exact_mod_cast this
    let L : lo.Stamp i _ _ _ _ := ⟨(r.tip i).tgt h,et,em,es⟩
    let D : Locket R.p R.k R.σ R.n :=
      ⟨τ.pre,τ.x,τ.y,τ.post,τ.rx,τ.ry,a,p.t,p.m,p.m + S.buffer,
        H.level.range,L.level.range,H.level.room,L.level.room⟩
    obtain ⟨z,Z,-,ze,-,zw,s⟩ := payload.gear H.fits L.fits H.throttle L.throttle
    obtain ⟨P,hp⟩ := cameoTip D (lo := lo) (hi := hi)
      L H (Z := Z) (high := high) (F := F) ze zw s strict
    refine ⟨P,fun e x n => ?_⟩
    have al : lo.ground i P.low ≫ r.dst.trimmings lo.fits =
        hi.ground i high ≫ S.trimmings hi.fits := by
      rw [P.over]
      have t : r.dst.trimmings lo.fits = r.dst.trimmings L.fits := by
        congr
      exact (congrArg (f ≫ ·) t).trans (payload.aux H.fits L.fits).symm
    have f0 := hi.ground_trim i high
    rw [lo.legend_trim _ _ f0 al, hi.legend_trim _ _ f0 rfl]
    exact ((hp x).tint f0 _).faces n

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

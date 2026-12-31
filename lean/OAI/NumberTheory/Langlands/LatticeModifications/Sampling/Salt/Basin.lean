module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Home
import OAI.NumberTheory.Langlands.AG.Cup.Tether.SlipSquare

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open Langlands

open Langlands.AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Brooke

variable {P : Layer S}
  {C : Coast D O σ d} {C' : Coast D P σ d}
  [NeZero P.level] {u : Floe C' C} (w : Dock u)
  [ChartDimAPI R.k] [Brooke.Sound R] [MiniEtaleAPI R.k]

local notation "n" => S.overhead O.level + d
local notation "n'" => S.overhead P.level + d

structure Basin : Prop where
  W : Charted w.W
  Z : Charted w.Z
  Wdim : DimLE w.W (n' + 1)
  Zdim : DimLE w.Z n'
  mini : MiniEtale w.i

open Cup.Tether.SlipSquare in
private lemma mini (hw : Charted w.W) : MiniEtale w.i := by
  let c₀ := mid u.heat (.id_horiz _)
  have t : IsPullback c₀.u c₀.v u.ice O.forget := by
    simpa only [Category.id_comp] using c₀.pb
  have src := C.valid.layer.charted
  have src' := C'.valid.layer.charted
  have b := (Bay.strand S O.level).charted
  have b' := (Bay.strand S P.level).charted
  have hx := b'.pullback src b t
  have gap : MiniEtale c₀.i := .of_comp
    (by rw [c₀.left, Category.id_comp]; exact Brooke.mini C'.valid.layer)
    ((Brooke.mini C.valid.layer).base src b b' t.flip) hx
  let c : Mid u.heat u.total := ⟨w.W,w.a,w.p,w.top,w.i,w.ia,w.ip⟩
  obtain ⟨_,_,_,sq⟩ := cross c₀ c u.total (Category.comp_id _) (Category.comp_id _)
  exact gap.base src' hx hw sq

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ECyAPI R.k] [Brooke.Gauge R] [MeadowQP R.toGround] [Finite σ] [FlatAPI R.k] [Slick R.k]
  [AngleLaw R]

lemma Dock.rise (h : Spring C) (h' : Spring C')
    {z : ECy C.Y.space (n + 1)} {z' : ECy C'.Y.space (n' + 1)}
    (hz : C.Y.Flow z) (hz' : C'.Y.Flow z') :
    Basin w ∧
    z' = ECy.pull w.i (ECy.cap ((cog O P u.ice).base w.top) (n' + 1) z) := by
  have lo := Bay.strand S O.level
  have hi := Bay.strand S P.level
  have hw := hi.charted.pullback C.valid.charted lo.charted w.top
  have mi := mini w hw
  have room := Brooke.Sound.room S u.p.le
  have hy := room.charted w.left h.firm.sp
  have yd : DimLE w.Z n' := by
    convert room.dim w.left h.firm.sp h.small using 1
    omega
  let B : Strand S P.level ×ₛ R.meadow σ ⟶ Strand S O.level ×ₛ R.meadow σ :=
    prod.lift (prod.fst .. ≫ u.ice) (prod.snd ..)
  have t : IsPullback (prod.fst ..) B u.ice (prod.fst ..) :=
    rect_factor (prod.isPullback ..) (prod.isPullback ..) rfl rfl
  let A := prod.lift w.a (w.p ≫ C.Y.vec)
  have t' : IsPullback A w.p B C.Y.vRaw := by
    refine .of_right w.top ?_ t
    exact prod.hom_ext w.top.w rfl
  have low := h.wash hz
  have high := h'.wash hz'
  have wd : DimLE w.W (n' + 1) := low.room high t' (v := w.v) hy (yd.mono (by omega))
    (by intro; rw [C.cover, w.right.range_ptMap]; exact (em _).symm)
  refine ⟨⟨hw,hy,wd,yd,mi⟩,?_⟩
  have eq : w.i ≫ A = C'.Y.vRaw :=
    prod.hom_ext w.ia (by
      change w.i ≫ w.p ≫ C.Y.vec = C'.Y.vec
      rw [← Category.assoc,w.ip,u.vec])
  have deg : (cog O P u.ice).HasDegree (n + 1 - (n' + 1)) := by
    convert cog_degree O P u.ice using 1
    omega
  have sound := cog_sound O P u.ice
  have := (MeadowQP.pqp (G := R.toGround) σ).good
  have c := boxOp_left (prod.isPullback ..) (prod.isPullback ..) (S.strand O.level)
    (R.meadowOp σ) sound.base (.of_good _) (cog O P u.ice) sound.rep t.w rfl
  rw [show (S.strand _).chain _ = _ from sound.eval] at c
  have done := low.rise high t' wd mi eq w.open_ (deg.base t) c.symm
  rw [Op.base_base] at done
  exact done

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

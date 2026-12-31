module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteSong
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteFlight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteClip
import OAI.NumberTheory.Langlands.AG.Wing.Char
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.AG.ImageCover

/-! # The scalar cloak -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

namespace Kite
variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ} {n : ℕ+}

def solo (T : Trait W) (l : ℕ) : Model (Layer.plain W l) T := Stage.trivial _

lemma generic_plain_dense (T : Trait W) : Dense (Layer.plain W l).generic := by
  have p : AG.Wing.Plain (W.table l) (Nat.card (W.Full l)) :=
    ⟨_, inferInstance, rfl, _, W.glyph_open l⟩
  have := (p.aff Unit).preirr
  have := (W.yard_pe l).isHomeomorph.isOpenEmbedding.preirreducibleSpace
  rw [clip_gen T 1]
  intro x
  induction x using Pt.inductionField with | point F x =>
    apply ((Sec.isClosed_zeroSet _ (Line.one _).isLine.isBundle).isOpen_compl.dense ?_) _
    let A := CommAlgCat.of R.k F
    let y : (Layer.plain W l).space A := ((1 : R.Coord A), x.2)
    refine ⟨point y ⊥, ?_⟩
    rw [Set.mem_compl_iff, Sec.zeroSet_field]
    change (core.proj R.p A).hom ((1 : R.Coord A)^1) ≠ 0
    rw [one_pow, map_one]
    exact (one_ne_zero (α := F))


private lemma olive_ribbon : AG.Wing.Ribbon R.p (W.clip l n) (W.olive l) where
  mono := inferInstance
  zero := Sec.ext fun A _ =>
    (congrArg (core.proj R.p A).hom (zero_pow n.pos.ne')).trans (map_zero (core.proj R.p A).hom)
  lift f h :=
    have a := line_power R.toGround (f ≫ (Layer.plain W l).t) n
      (fun _ x => congrArg (fun g => g.eval x) h)
    ⟨f ≫ (Layer.plain W l).base, Space.hom_ext fun _ x => Prod.ext (a x).symm rfl⟩

variable (T l n)

def bar : EStamp (solo T l).gd :=
  EStamp.viaInv (L := .one _) (s := W.clip l n) (by
    rintro A _ _ a ⟨rfl, rfl⟩
    rfl)

def bare : EStamp (solo T l).gd := ⟨.one _, 𝟙 _⟩

lemma bare_ideal : (bare T l).ideal = ⊤ := QIdeal.Stamp.ideal_one

lemma bare_supp : (bare T l).supp = ∅ := by simp [EStamp.supp, bare_ideal]

lemma bar_supp : (bar T l n).supp = (W.clip l n).zeroSet := by
  rw [Sec.zeroSet_eq]
  exact congrArg (·ᶜ) (QIdeal.Stamp.good_ofSec (.one _) _)

private lemma rate {X : Space R.k} (s : (unit X).Sec) {G : GD X}
    (h : (EQC.unit G).Inv s) {A} (x : X A) :
    (EStamp.viaInv (L := .one G) h).ideal.val x = Ideal.span ({s.eval x} : Set A) :=
  QIdeal.Stamp.val_ofSec (.one X) s (Line.Frame.one x)

lemma solo_bands : Bands (solo T l) n (bar T l n) (bare T l) := by
  intro A x
  rw [bare_ideal, QIdeal.val_top, Ideal.mul_top]
  unfold bar
  erw [rate]
  exact congrArg (fun b => Ideal.span {b}) (clip_val x T n)


variable [ChartedAPI R.k] [CourtyardAPI R.k]

lemma plain_pqp : PerfectQP (Layer.plain W l).space :=
  let e : R.line ≅ R.meadow Unit := {
    hom := ⟨fun x _ => x, fun _ _ => rfl⟩
    inv := ⟨fun f => f (), fun _ _ => rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }
  (PerfectQP.of_iso (e ≪≫ asIso (R.meadowPerf Unit)) (Shape.tent_pqp Unit)).prod (W.atlas_pqp l)

lemma plain_valid : (Layer.plain W l).Valid :=
  ⟨(plain_pqp l).charted, fun _ _ h => h.etale, .of_isIso (𝟙 _) _⟩

lemma solo_pol [AmpleAPI] : (solo T l).Polarized where
  layer := plain_valid l
  charted := (plain_pqp l).charted
  proper := .of_isIso (𝟙 _)
  iso := .of_isIso (𝟙 _) _
  dense := by
    unfold Model.generic
    change Dense (ptMap (𝟙 (Layer.plain W l).space) ⁻¹' _)
    simpa [Set.preimage] using generic_plain_dense (l := l) T
  ample := ⟨.one _, (ClosedImm.of_isIso (𝟙 _)).affine.quasiAffine⟩


variable [Gr.StageAPI R.k]

lemma blank_side (tr : Moves R) (h : 0 < l) :
    Fastens (solo T l) (bare T l) (bar T l n) (blank W l)
      ((blank W l).map ≫ W.olive l) := by
  have := (blank_pqp (W := W) (l := l)).qcSepScheme
  have : QcSepScheme (solo T l).space := (plain_pqp l).qcSepScheme
  have := blank_empty (W := W) (l := l)
  exact ⟨(blank W l).equivariant.trans (W.olive_equivariant l T), rfl,
    .of_empty (relZariski _) blank_empty, blank_pqp, by simp [bare_supp, this], fun x => isEmptyElim x,
    fun k => sings_blank tr h k⟩

lemma full_side (tr : Moves R) (h : 0 < l) :
    Fastens (solo T l) (bar T l n) (bare T l) (full W l) (W.olive l) := by
  have := (W.atlas_pqp l).charted.isPerfect R.p
  have := (plain_valid (W := W) l).charted.isPerfect R.p
  have s := olive_ribbon (W := W) (l := l) (n := n)
  have c := s.closed (L := Line.one _)
  exact ⟨W.olive_equivariant l T, rfl, c, W.atlas_pqp l,
    (s.range.symm.trans (bar_supp ..).symm), by simp [bare_supp], fun k => sings_full tr h k⟩


end Kite

open Kite

theorem kiteAPI (R : Roster) [ChartedAPI R.k] [CourtyardAPI R.k]
    [Gr.StageAPI R.k] [AmpleAPI] [GearAPI R] [BlowupAPI]
    (tr : Moves R) : KiteAPI R where
  cargo h := Gear.cargo (plain_valid _) tr h
  scalar {W} T {l} h n :=
    ⟨_, solo_pol T _, inferInstanceAs (IsIso (𝟙 (Layer.plain W l).space)),
     (solo_bands T _ n).cloak (solo_pol T _) (blank_side T _ n tr h) (full_side T _ n tr h),
     fun _ x => congrArg (fun I => I.val x) (bare_ideal T l)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

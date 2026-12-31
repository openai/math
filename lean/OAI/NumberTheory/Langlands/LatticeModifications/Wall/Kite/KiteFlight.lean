module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteRig
public import OAI.NumberTheory.Langlands.AG.StampIso
import OAI.NumberTheory.Langlands.AG.Wing.Char
import OAI.NumberTheory.Langlands.AG.IsBlowup.Free
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-! # Cargo -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

namespace Kite
variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ} {n : ℕ+}

open QIdeal

lemma bands_local {M : Model (Layer.plain W l) T} {e b : EStamp M.gd}
    (h : ∀ ⦃A : CommAlgCat.{0} R.k⦄ [IsLocalRing A] (x : M.space A),
      e.ideal.val x * b.ideal.val x = Ideal.span {M.param.val x ^ (n : ℕ)}) :
    Bands M n e b := by
  intro A x
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  let B := CommAlgCat.of R.k (Localization.AtPrime P)
  have : IsLocalRing B := inferInstanceAs (IsLocalRing (Localization.AtPrime P))
  let φ : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k A (Localization.AtPrime P))
  change Ideal.map φ.hom _ = Ideal.map φ.hom _
  rw [Ideal.map_span, Set.image_singleton, map_pow, Ideal.map_mul,
    ← QIdeal.naturality, ← QIdeal.naturality, h]
  exact congrArg (fun z => Ideal.span {z^(n : ℕ)}) (M.param.map φ x).symm

lemma clip_val {A} (x : (Layer.plain W l).space A) (T : Trait W) (n : ℕ+) :
    ((W.clip l n).eval x : A) = ((Layer.plain W l).param T).val x ^ (n : ℕ) :=
  map_pow (core.proj R.p A).hom _ _

lemma clip_gen (T : Trait W) (n : ℕ+) :
    (Layer.plain W l).generic = (W.clip l n).zeroSetᶜ := by
  rw [Layer.generic_eq _ T]
  ext x
  induction x using Pt.inductionField with | point F x =>
    apply not_congr
    rw [Sec.zeroSet_field _ x, Sec.zeroSet_field _ x]
    erw [clip_val x T]
    exact (pow_eq_zero_iff n.pos.ne' (M₀ := F)).symm


namespace Gear
variable {ι : Type} {K : Kite W ι l} (g : K.Gear T n)

include g in
lemma generic : (Layer.plain W l).generic ⊆ K.F.w.ideal.good := by
  rw [clip_gen T n, ← g.good.clip]
  intro x
  induction x using Pt.inductionField with | point F x =>
    intro hx hl
    have e : (K.F.δ.eval x : F) ∈ K.F.w.ideal.val x := by
      rw [Wing.Stem.ideal, val_span]
      exact Ideal.subset_span ⟨none, rfl⟩
    exact hx ((Sec.zeroSet_field ..).mpr
      (hl e))

variable [BlowupAPI]

lemma valid [ChartedAPI R.k] (v : (Layer.plain W l).Valid) : g.hold.M.Valid where
  layer := v
  charted := g.pqp.charted
  proper := BlowupAPI.proper g.lamp.blowup
  iso := g.lamp.blowup.free.mono g.generic
  dense := by
    rw [Model.generic, clip_gen T n, ← g.good.clip, Set.preimage_compl, ← Sec.zeroSet_pull]
    exact g.dense

def tag : EStamp g.hold.M.gd := g.lamp.stamp.pull g.sling.through

def tail : EStamp g.hold.M.gd :=
  (EStamp.viaInv (L := g.lamp.stamp.L) (s := K.F.b)
    (fun _ _ _ _ a => g.lamp.b_invariant a)).pull g.sling.through

lemma tag_supp : g.tag.supp = K.F.stamp.sec.zeroSet := by
  rw [Sec.zeroSet_eq, Stamp.nonvanishing_sec]; rfl

lemma tail_supp : g.tail.supp = K.F.b.zeroSet := by
  rw [Sec.zeroSet_eq]
  exact congrArg (·ᶜ) (Stamp.good_ofSec K.F.v.L K.F.b)


lemma bands : Bands g.hold.M n g.tag g.tail := by
  apply bands_local
  intro A _ x
  obtain ⟨b⟩ := Line.Frame.nonempty K.F.stamp.L x
  change K.F.stamp.ideal.val x * (Stamp.ofSec K.F.stamp.L K.F.b).ideal.val x = _
  erw [Stamp.val_frame _ b, Stamp.val_ofSec _ _ b, Ideal.span_singleton_mul_span_singleton,
    mul_comm, ← Stamp.app_frame]
  congr 2
  exact (congrArg (fun u => u.eval x) (show K.F.b.map K.F.e = (W.clip l n).pull K.F.π from
    g.good.clip ▸ K.F.eb)).trans (clip_val _ T n)


variable [ChartedAPI R.k]

lemma polarized (v : (Layer.plain W l).Valid) : g.hold.M.Polarized :=
  let e : g.tag.Vertical g.hold.M.param := g.bands.vertical
  ⟨g.valid v, e.primal, BlowupAPI.ample g.lamp.blowup K.F.stamp K.F.ideal_stamp⟩

variable [GearAPI R]

lemma s_fast (tr : Moves R) (h : K.Strong T n) : Fastens g.hold.M g.tail g.tag g.hold.S K.F.rs :=
  ⟨g.eq_rs, g.s_eq, g.closed_s,
   closed_smooth_pqp (f := K.F.rs) (X := K.base.S.perfection R.p) g.closed_s g.pqp g.smooth_s,
   by rw [tail_supp, g.foot.strict.range]; rfl, by
     erw [tag_supp, Set.preimage_compl, ←Sec.zeroSet_pull]; exact g.dense_s,
   fun k => (g.ascends tr h k).1⟩

lemma q_fast (tr : Moves R) (h : K.Strong T n) : Fastens g.hold.M g.tag g.tail g.hold.Q K.F.rq :=
  ⟨g.eq_rq, g.q_eq, g.closed_q,
   closed_smooth_pqp (f := K.F.rq) (X := K.base.Q.perfection R.p) g.closed_q g.pqp g.smooth_q,
   by rw [tag_supp, g.foot.bubble.range]; rfl, by
     erw [tail_supp, Set.preimage_compl, ←Sec.zeroSet_pull]; exact g.dense_q,
   fun k => (g.ascends tr h k).2⟩


lemma cargo [AmpleAPI] (v : (Layer.plain W l).Valid) (tr : Moves R)
    (h : K.Strong T n) : Nonempty (K.Cargo T n) := by
  obtain ⟨g⟩ := GearAPI.gear h.toGood
  let c := g.bands.cloak (g.polarized v) (g.s_fast tr h) (g.q_fast tr h)
  exact ⟨{ c with
    toHold := g.hold
    polarized := g.polarized v
    blowup := g.lamp.blowup
    equivariant_q := g.eq_q
    equivariant_d := g.eq_d
    equivariant_ds := g.eq_ds
    equivariant_dq := g.eq_dq
    rs := c.s
    rq := c.q
    rs_sp := rfl
    rq_sp := rfl
    ideal := K.F.ideal_stamp }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Gear

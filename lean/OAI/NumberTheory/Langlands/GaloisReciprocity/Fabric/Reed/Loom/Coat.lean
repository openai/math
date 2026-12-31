module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Span
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Toll
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WingMeet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Rust
import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Ambient coat from board sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (w : NNReal)

def coat (d : Spot c b i) : Skin c A b i w :=
  paint c (L.r s).x w ((L.r s).sec w (raw d))

theorem coat_marked (d : Spot c b i) :
    L.Marked s w ((L.r s).sec w (raw d)) (L.coat s w d) :=
  paint_stroke c (by rw [← L.swap_y s]; exact (L.ne s).symm) (A.Γ_const _ _ _)

theorem coat_mono : Monotone (L.coat s w (i := i)) :=
  fun _ _ h => ((L.coat_marked s w _).le (L.coat_marked s w _)).mpr
    ((A.gammaLaws _ _).mono h)

open OrderDual in
theorem coat_span {ι : Type*} (d : ι → Spot c b i) :
    L.coat s w (⨆ a, d a) = ⨆ a, L.coat s w (d a) := by
  apply ((L.coat_marked s w _).eq (L.span s w _ _ (fun _ => L.coat_marked s w _))).mpr
  have h : raw (⨆ a, d a) = ⨅ a, raw (d a) := by
    unfold raw
    rw [ofDual_iSup]
    exact ((board c).incl.rankHom _).map_iInf _
  rw [h]
  exact (A.gammaLaws _ _).iInf _

theorem coat_bot : L.coat s w (⊥ : Spot c b i) = ⊥ := by
  simpa only [iSup_of_empty] using L.coat_span s w (Empty.elim (C := Spot c b i))

theorem coat_lower (d : Spot c b i) :
    w * rk d ≤ rk (L.coat s w d) := by
  rw [(L.coat_marked s w _).rank,one_raw,mul_sub,mul_one]
  exact sub_le_sub_left (sec_upper _ _) _

theorem coat_upper {d : Spot c b i} {ε : ℝ} (h : (L.toll s).bill d ≤ ε) :
    rk (L.coat s w d) ≤ w * rk d + ε := by
  rw [bill] at h
  rw [(L.coat_marked s w _).rank,one_raw,mul_sub,mul_one]
  have k := EReal.coe_le_coe_iff.mp (((L.r s).sec_deficit_le (raw d) w).trans h)
  linarith only [k]

theorem coat_covers (d : Spot c b i) (X : Shape c.sky) (hw : s.mass X.thick < w) :
    (L.deck s).read (L.spatter X d) w ≤ L.coat s w d := by
  rw [(L.read_dye s _ hw).le (L.coat_marked s w _),dye,facet_spatter]
  exact (L.r s).sec_red ..

variable {w} in
theorem coat_rad {v : NNReal} (h : v ≤ w) (p) (d : Spot c b i) :
    (c.seat A).rad _ p v w (L.coat s w d) = L.coat s v d :=
  (((L.coat_marked s w d).rad p v).eq (L.coat_marked s v d)).mpr
    ((L.r s).sec_rad h _ p)

include L in
theorem skin_rank (i : Alphabet) : rk (⊤ : Skin c A b i w) = w := by
  have h : L.Marked .low (i := i) w ⊥ ⊤ := Stroke.bot ..
  rw [h.rank,rk_bot,sub_zero]

theorem coat_top : L.coat s w (⊤ : Spot c b i) = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  have hr : rk (⊤ : Spot c b i) = 1 := (field c b).rk_top i
  simpa only [L.skin_rank,hr,mul_one] using L.coat_lower s w (⊤ : Spot c b i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

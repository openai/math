module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Foot
import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongWeak

/-! # Directional masses on a tour -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Alto
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
variable (c : Alto B i)
open AlgebraicGeometry.Langlands.CFF

abbrev song := c.b.song.pixel _ c.front

abbrev line (H : Hasse s₀ d) (i : Fin d) := H.L.pull (GD.Pixel.down (H.sub i))

abbrev vec := (H.sec i.castSucc).eval c.song.gen

def mass (w : c.K.Places) : ℚ := c.song.order (line H i) w c.vec

lemma mass_nonneg (w) : 0 ≤ c.mass w :=
  c.song.order_section_nonneg (line H i) _ (H.invariant i.castSucc) w

variable (v : Atrium H)
include v

lemma vec_ne : c.vec ≠ 0 := by
  have := c.a.wire.read i c.song.gen (c.g ≫ c.K.regGen c.L) c.generic
  intro e
  unfold vec at e
  apply c.foot_nz v
  apply Subtype.ext
  change (c.g ≫ c.K.regGen _) _ = 0
  rw [this,e]
  exact map_zero (QC.Line.Frame.coeffL _)

lemma total :
    ∀ᶠ U in atTop, price H.line c.b = H.q * ∑ w ∈ U, (c.mass w : ℝ) := by
  classical
  let h := c.song.order_finite (line H i) c.vec
  have k : price H.line c.b = H.q * c.song.degreeR (EPicR.cls (line H i)) := by
    rw [line,←EPicR.pull_cls,c.song.degreeR_pull]
    rw [price_eq _ _ c.over,Hasse.line,map_smul]
    rfl

  filter_upwards [eventually_ge_atTop h.toFinset] with U hu
  rw [k,c.song.degreeR_cls_sum (line H i) (c.vec_ne v) U]
  · rfl
  exact fun w hw => by_contra fun g => hw (hu (h.mem_toFinset.mpr g))

lemma mass_coeff (w) :
    ∃ a : c.K.Loc w,
      c.K.locGen w a ≠ 0 ∧ c.mass w = c.K.ord w (c.K.locGen w a) ∧
        ∀ {A} (p : Face H) (f : p.A ⟶ A) (h : c.K.Loc w ⟶ A)
          (_ : p.point f = Y.spIncl.app (Y.special.space.map h (c.b.sat w).pt)),
          Associated (p.values f i) (h a) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (line H i).val (c.song.loc w)
  refine ⟨_,?_, c.song.order_section _ _ (H.invariant i.castSucc) w e,?_⟩
  · erw [← e.coeff_map (c.K.locGen w) rfl,
      (H.sec i.castSucc).naturality, ← H.invariant i.castSucc (c.song.edge w)]
    exact (Net.coeff_ne _).mpr (fun z => c.vec_ne v <|
      ((line H i).sheaf.act_bij (c.song.edge w)).injective (z.trans (map_zero _).symm))
  intro A p f h g
  change Associated (f _) _
  let z := (H.step i).space.map h (c.song.loc w)
  erw [p.wire.read i z f g,←e.coeff_map h rfl,(H.sec i.castSucc).naturality]
  let d : (line H i).val.Frame z :=
    (p.wire.frame ((H.elm i).app z) f g).pull (H.elm i)
  refine ⟨(e.map h rfl).ratio d,?_⟩
  exact ((e.map h rfl).coeff_smul _ _).symm.trans
    (congrArg _ (d.coeff_smul_vec _))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Alto

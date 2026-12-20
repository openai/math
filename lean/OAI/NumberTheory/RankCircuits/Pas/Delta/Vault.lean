/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Depth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
set_option synthInstance.maxSize 4096

variable (z : Station) (s : Slot) (p : HPrime) (i : ℕˢ)

/-- Hot room of the vertical lens. -/
def vault : z.H.Obj :=
  (z.powY s p .canon i).range.quo

/-- VL epi. -/
def vl : z.Y s p .canon ⟶ₕ z.vault s p i :=
  (z.powY s p .canon i).range.proj

@[legal] lemma legal_vault : Legal z.vault := by unfold vault; legal
@[legal] lemma legal_vl : Legal z.vl := by unfold vl vault; legal

lemma vl_surjective : (z.vl s p i).Surjective :=
  (z.powY s p .canon i).range.proj_surjective

lemma vl_ker : (z.vl s p i).ker = (z.powY s p .canon i).range :=
  (z.powY s p .canon i).range.proj_ker


/-- VL projection on cuts. -/
def etch (U : (z.X s).Sub) : (z.vault s p i).Sub :=
  (z.vl s p i).image (z.paint s p .canon U)

@[legal] lemma legal_etch : Legal z.etch := by unfold etch; legal


lemma dim_etch_eq (U : (z.X s).Sub) :
    (z.etch s p i U).dim = (z.paint s p .canon U).leak (z.powY s p .canon i).range := by
  rw [etch, Depth.dim_image_eq_leak, vl_ker]

variable {p}

lemma etch_mono (hp : z.Has p) : Monotone (z.etch s p i) :=
  fun _ _ e => (z.vl s p i).image_mono ((z.home s .canon).red_mono hp e)

lemma etch_bot (hp : z.Has p) : z.etch s p i ⊥ = ⊥ := by
  rw [etch, paint,(z.home s .canon).red_bot hp, Hom.image_bot]

lemma etch_top (hp : z.Has p) : z.etch s p i ⊤ = ⊤ := by
  rw [etch, paint,(z.home s .canon).red_top hp]
  exact (z.vl_surjective s p i).range

lemma leak_etch_le (hp : z.Has p) (U V : (z.X s).Sub) :
    (z.etch s p i U).leak (z.etch s p i V) ≤
      (z.etch s p i (U ⊔ V)).dim - (z.etch s p i V).dim := by
  rw [Sub.leak_eq]
  exact sub_le_sub_right (Sub.dim_mono (sup_le (z.etch_mono s i hp le_sup_left)
    (z.etch_mono s i hp le_sup_right))) _

end OAI.NumberTheory.RankCircuits.Square.Station

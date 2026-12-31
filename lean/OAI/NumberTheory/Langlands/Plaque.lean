module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Tray

/-!
# Supported op with its orientation specification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Op
open Space _root_.CategoryTheory
variable {k : Type} [CommRing k] {D L Y : Space k}

lemma sidecar_pb (f : D ⟶ L) (q : D ⟶ Y) (P : Space k) :
    IsPullback prod.fst (prod.lift (prod.map q (𝟙 P)) (prod.fst ≫ f))
      (prod.lift q f) (prod.map prod.fst (𝟙 _)) := by
  refine .mk' rfl ?_ ?_
  · exact fun _ _ _ e e' => prod.hom_ext e (congrArg (· ≫ prod.fst ≫ prod.snd) e')
  · exact fun _ x y e => ⟨prod.lift x (y ≫ prod.fst ≫ prod.snd), rfl,
      prod.hom_ext (prod.hom_ext (by have := congrArg (· ≫ prod.fst) e; exact this) rfl)
        (by have := congrArg (· ≫ prod.snd) e; exact this)⟩

end OAI.NumberTheory.Langlands.AG.Op

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable (L : SlotLevel (S.profile i).word)

/-- Base universal ambient (relative to base lattices).
Includes auxiliaries. -/
abbrev Room : Space R.k :=
  uAtlas R.p R.k R.σ (S.profile i).word L.l ×ₛ S.auxiliary

abbrev Strip : Space R.k :=
  uBranch.piece R.p R.k R.σ (S.profile i).word L.a L.t L.l ×ₛ S.auxiliary

abbrev mark : Strip L ⟶ Room L :=
  prod.map (L.spine R.p R.k R.σ) (𝟙 _)

abbrev target : Strip L ⟶ Packet S i L.a :=
  prod.map (pb.snd ..) (𝟙 _)

abbrev far : Room L ⟶ latSpace R.p R.k R.n R.E :=
  prod.fst ≫ returnLeg.base ..

abbrev spanMap : Strip L ⟶ Packet S i L.a ×ₛ latSpace R.p R.k R.n R.E :=
  prod.lift (target L) (mark L ≫ far L)

variable [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

/-- Supported operational expansion. -/
def principal (e : Ray S i) : S.Scroll i L.a →ₗ[ℚ] Op (mark L) :=
  (Op.capOut (A.pull prod.snd (S.trimPower i e.exp)) _).comp
    ((Op.baseₗ (prod.map_fst_pb _ _)).comp (uBranch.pd _ _ (bounded.ι ..)))

open Classical in
def interpret : Bundle S i L.a →ₗ[ℚ] Op (mark L) :=
  ∑ e, (principal L e).comp (LinearMap.proj e)

def roomOrient : Op (far L) :=
  (returnLeg.orient ..).thenAs (S.auxOrient.base (prod.isPullback _ _).flip) rfl

def spanOrient : Op (spanMap L) :=
  (uBranch.orient L.t L.l (bounded.ι R.p R.k R.σ _ L.a)).base
    (Op.sidecar_pb (L.spine R.p R.k R.σ ≫ returnLeg.base ..) (pb.snd ..) _)

/-- Interpretation law, including calibration (joint commutation). -/
structure Speaks : Prop where
  room : (roomOrient L).Strong (-(S.dim : ℤ) - jetDim R.n R.E L.l)
  calibrated : (spanOrient L).Calibrated (-(jetDim R.n R.E L.l : ℤ))
  rule (x : Bundle S i L.a) :
    (roomOrient L).thenAs (interpret L x) rfl =
      ((assemble x).base (prod.isPullback _ _)).thenAs (spanOrient L) rfl
  bijective : Function.Bijective (interpret L)
  order (x : Bundle S i L.a) (j : ℤ) : x.Order j ↔ (interpret L x).HasDegree j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

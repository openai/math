module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Whir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise
import OAI.NumberTheory.Langlands.AG.Cup.Factor

/-! Thin-dimensional cartesian tests and covers by orchards. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Set

variable {R : Roster} {S : Shape R} {l : ℕ}
  {X Y : Space R.k} {O : Layer S}

namespace Shape

/-- Thin-dimensional, with raw actors. -/
structure Stand (S : Shape R) (f : X ⟶ S.atlas l) : Prop where
  charted : Charted X
  dim : DimLE X (S.overhead l)
  cart : ∃ (G : GD X) (F : G.Map (S.gd l) f), Cup.Cart F

end Shape

structure Orchard.Cover {ι : Type} (b : ι → Badge S (baseAlg R.k)) (f : X ⟶ S.atlas l)
    : Prop extends Orchard b l where
  sub : range (ptMap f) ⊆ (⋃ i, (b i).canopy l)

lemma Orchard.Cover.close {ι : Type} [Finite ι] {b : ι → Badge S (baseAlg R.k)}
    {f : X ⟶ S.atlas l} (h : Orchard.Cover b f) :
    closure (range (ptMap f)) ⊆ ⋃ i, (b i).canopy l :=
  closure_minimal h.sub (isClosed_iUnion_of_finite fun i => (h.gaze i).closed)

lemma Orchard.Cover.pre {ι : Type} {b : ι → Badge S (baseAlg R.k)}
    {f : X ⟶ S.atlas l} (h : Orchard.Cover b f) (g : Y ⟶ X) :
    Orchard.Cover b (g ≫ f) :=
  ⟨h.toOrchard, by
    rintro _ ⟨x,rfl⟩
    rw [ptMap_comp]
    exact h.sub (mem_range_self _)⟩

lemma Badge.low_mem_canopy (b : Badge S (baseAlg R.k)) (l : ℕ) :
    ratPt (b.low l) ∈ b.canopy l :=
  (S.gd l).subset_hull (show _ ∈ ({_} : Set _) from (beneath _).symm)

namespace Shape

variable {f : X ⟶ S.atlas l}

lemma Stand.stage {G : GD X} (hx : Cup.Stage (S.gd l) G f) (hd : DimLE X (S.overhead l)) :
    S.Stand f :=
  ⟨hx.charted,hd,G,hx.cart⟩

lemma Stand.screen_stage {G : GD X} {f : X ⟶ O.sp}
    (hx : Cup.Stage O.spAct.gd G f) (hd : DimLE X (S.overhead O.level)) :
    S.Stand (f ≫ O.spBase) := by
  obtain ⟨F,h⟩ := hx.cart
  exact ⟨hx.charted,hd,G,_,h.trans O.equivariant_spBase.actor_cart⟩

lemma Stand.whir [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
    [NeZero l] [S.WhirAPI] (h : S.Stand f) : S.Whir f := by
  obtain ⟨_,_,c⟩ := h.cart
  exact (S.whirLaw l).cart h.charted h.dim c

variable [ChartDimAPI R.k] [NeZero l] [S.BedAPI]

lemma Stand.raw (hx : Cup.Thin (S.gd l) (S.overhead l) f) : S.Stand f :=
  ⟨hx.charted,hx.dim,_,_,Cup.cart_restrict hx.charted
    (S.bed l).fresh.toAiry hx.closed hx.stable⟩

lemma Stand.closure_thin (h : S.Stand f) :
    Cup.Thin (S.gd l) (S.overhead l) ((S.atlas l).red (closure (range (ptMap f)))).ι := by
  obtain ⟨_,_,c⟩ := h.cart
  have ha := (S.bed l).charted
  exact ⟨ha.red isClosed_closure.isLocallyClosed,
    (Cup.Slim.closure_range_image h.charted ha f h.dim).dim_red ha isClosed_closure,
    ha.red_closed isClosed_closure,
    by rw [range_red]; exact c.stable.close ha (S.bed l).fresh.toAiry⟩

lemma Stand.eye (h : S.Stand f) (hi : IrreducibleSpace X.Pt) :
    (S.gd l).Eye (S.overhead l) (closure (range (ptMap f))) :=
  ⟨isClosed_closure, by simpa only [range_red] using h.closure_thin.stable,
   h.closure_thin.dim,(by
    rw [← image_univ]; exact ((IrreducibleSpace.isIrreducible_univ _).image _ (continuous_ptMap f).continuousOn).closure)⟩

lemma Stand.cover [S.CanopyAPI] (h : S.Stand f) :
    ∃ (n : ℕ) (b : Fin n → Badge S (baseAlg R.k)), Orchard.Cover b f := by
  have a := h.closure_thin.stable
  rw [range_red] at a
  obtain ⟨n,b,hb,e⟩ := exists_orchard isClosed_closure a
    (Cup.Slim.closure_range_image h.charted (S.bed l).charted f h.dim)
  exact ⟨n,b,hb,e ▸ subset_closure⟩

end Shape

variable [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
  [RiseAPI R] [NeZero O.level]

lemma Layer.Valid.stem (ho : O.Valid) : MiniEtale O.spBase :=
  (RiseAPI.raw ho (NeZero.pos _)).2.1

variable [ChartDimAPI R.k] [S.BedAPI]

lemma Layer.Valid.bed (ho : O.Valid) : O.spAct.gd.Bed (S.overhead O.level) :=
  (S.bed _).lift (RiseAPI.raw ho (NeZero.pos _)).1 O.equivariant_spBase.actor_cart

lemma Shape.Stand.screen {f : X ⟶ O.sp} (ho : O.Valid)
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f) :
    S.Stand (f ≫ O.spBase) :=
  ⟨hx.charted,hx.dim,_,_,(Cup.cart_restrict hx.charted
    ho.bed.fresh.toAiry hx.closed hx.stable).trans O.equivariant_spBase.actor_cart⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

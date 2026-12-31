module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AtriumSetup
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CreditDelegate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.DegreePositiveAPI.Degree
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TaxRound
public import OAI.NumberTheory.Langlands.AG.GD.Tile
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.HassePure
import OAI.NumberTheory.Langlands.AG.GD.FreshHull

/-! # Licensing -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {σ : Type} [Finite σ] {Y : Deck O σ}
    {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {ct : Y.Activation r C} {cr : Y.Crest ct} {P : Y.Spar}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {L : EPicR s.gd}
    {vertical : Tariff Y D C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

omit [Finite σ] in
private lemma fair_taxes {d : ℕ} {H : Hasse s d} (k : Ledger H r)
    {A : Booth D.plaques X} {V : ℝ → Prop} (f : A.Fair V k.tolls d) :
    A.Fair V (taxes Y r d s H.line) d := by
  intro ξ px ε pe c
  obtain ⟨_,_,a,b,e,g,T,h⟩ := f ξ px ε pe c
  refine ⟨_,_,a,b,e,g,T,h.mono ?_⟩
  rintro j ⟨M,h,cost,v⟩
  refine ⟨M,h,fun wt I t => cost wt I ⟨?_,k.budget t⟩,v⟩
  obtain ⟨_,_,_,_,w,_⟩ := t
  exact w.nonneg

theorem licensed_of
    [ChartDimAPI R.k] [MeadowQP R.toGround] [∀ S : Shape R, LandAPI S]
    [DegreePositiveAPI R] [Tiler R] [BillingAPI R] [Exchange R]
    [Deck.LyricCredit R] [ReadingAPI] [MotionAPI] [Cup.API R.k]
    (effective : ∀ {S : Shape R} {O : Layer S} [NeZero O.level]
      {σ : Type} [Finite σ] {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ},
      Y.Firm d → Y.Selects s →
      ∀ z : ECy s.space (S.overhead O.level + d), Y.Wet s z → z.Effective)
    (port : ∀ {A : Space R.k} {G : GD A}, G.Tiled → G.TileBase → Cup.port G = ⊤) :
    Licensed R (creditLicense R) where
  fair := by
    intro S O _ σ _ Y D r F C ct cr P vertical s Z L cert high valid sel close still tiled pos X
      _ W world compat pol d hd
    have v := valid.firm hd
    have sx := s.space_charted v.sp
    have pure := v.HasDim_sel sel
    have airy := (LandAPI.fresh Y.special.act).toAiry
    have cart := s.cart_map v.sp airy
    have stage : Cup.Stage O.spAct.gd s.gd (s.inc ≫ Y.special.map) :=
      ⟨sx,sel.proper,_,cart.trans Y.special.equivariant.actor_cart⟩
    apply World.fair_of_rational ⟨stage,sx.dimLE_of_pure pure,effective v sel⟩
      (port tiled ((cart.airy airy).tileBase sx)) pos
    intro M rat pos
    obtain ⟨H,h,w,rfl⟩ := Tiler.cuts _ v.sp s d pure high tiled M rat pos
    obtain ⟨K⟩ := BillingAPI.supply r high valid sel still hd h
    have rings : Rings r H.line := by
      intro _ _ b hb _ mv
      rw [price_eq _ b hb]
      exact DegreePositiveAPI.pos v.layer v.sp high b mv _ hb tiled pos
    exact fair_taxes K.toLedger ((creditDelegates valid world cert pos).fair
      (Exchange.fair K P (atrium v sel high h w) rings still close cr cert.1 W world compat pol))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

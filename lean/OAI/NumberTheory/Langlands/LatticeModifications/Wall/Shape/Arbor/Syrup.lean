module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Sap.Scent
import OAI.NumberTheory.Langlands.AG.RedCore

/-!
# Syrup

Single-wire priced power on a finite-level test. We clear the price
downstairs; `pour` returns a section for one of its multiples on the
canopy. Its nonvanishing locus comes from downstairs by `Scent`.
Hence it descends, exactly (units on the fibers are constant). Pricing
can still be tested on the canopy even on perfect valuation rings,
not just fields.

Applying this construction also on the lower loci gives the Mint API.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory Hasse
open scoped TensorProduct
open canopy Cable

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
  {n : ℕ} {E : Type} {e : E}

namespace Sap.Scent

open Langlands

variable {s : Sap F n E}

def Costs (s : Sap F n E) (e : E) (σ : Sig s.b n) (v : Notch G) : Prop :=
  ∀ (A : ValEnv R.k) [PerfectRing A.R R.p] (x : canopy f A.R),
    point ((down f).app x) ⊥ ∈ v.sec.nonvanishing →
    ∃ t : ((s.action e).pair (s.std e) x).Price σ (fun w => A.val (A.ι w)),
      t.budget.normal = v.price A ((down f).app x)

lemma stamp [PerfectLocal R.p (canopy f)]
    (q : s.Scent (s.std e)) (σ : Sig s.b n) (hm : ∀ x, q.sig x ≤ σ)
    {c : ℚ ⊗[ℤ] EPic G} (hc : honey (s.action e) (s.std e) = EPic.pullQ (downMap F) c) :
    ∃ v : Notch G, v.Valid ∧ v.cls = RealCoeff.ratIn c ∧
      v.sec.nonvanishing = {x | q.sig x = σ} ∧ Costs s e σ v := by
  obtain ⟨d,hd,p,eq⟩ := RealCoeff.clear_rat c
  obtain ⟨i,hi,t,h,on,price⟩ := q.nectar.pour σ
    (fun x => by rw [← q.down_eq]; exact hm _)
    d hd (fun i => (i • p).rep.pull (downMap F))
    (fun i => by rw [← EPic.pull_cls, ← EPic.pull_cls]; simp)
    (by rw [hc, ← map_nsmul,eq,← EPic.pull_cls,one_smul,EPic.cls_rep]; rfl)
  obtain ⟨u,hu,hv,rfl⟩ := descend F s.tall (PerfectLocal.reduced R.p)
    (i • p).rep t h (U := {x | q.sig x = σ}) (by rw [on]; ext; simp [q.down_eq])
  let v : Notch G := ⟨_, u, ((i:ℝ)*d)⁻¹⟩
  refine ⟨v, ⟨by dsimp [v]; positivity, ⟨((i:ℚ)*d)⁻¹,by simp [v]⟩, hu⟩, ?_, hv, ?_⟩
  · dsimp [v,Notch.cls,EPicR.cls]
    rw [EPic.cls_rep,← rate_eq eq i,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,
      inv_smul_smul₀ (by positivity)]
  · intro A _ x hx
    rw [← v.price_pull (downMap F)]
    refine price A x ?_
    rw [← q.down_eq, ptMap_point]
    exact hv.subset hx

variable [PerfectLocal R.p (S.atlas l)] [PerfectLocal R.p (S.gd l).arr]
  [PerfectLocal R.p (S.atlas ⊤)] [PerfectLocal R.p (S.gd ⊤).arr]
  [PerfectLocal R.p X] [PerfectLocal R.p G.arr]

lemma restricted {Y : Space R.k} [PerfectLocal R.p Y] (g : Y ⟶ X) :
    PerfectLocal R.p (G.restrict g).arr := by
  suffices IsPullback (G.restrictMap g).arr
      (prod.lift (G.restrict g).src (G.restrict g).tgt) (prod.lift G.src G.tgt)
      (prod.map g g) from this.perfectLocal R.p
  apply isPullback_of_app
  · exact Space.hom_ext fun _ x => Prod.ext x.edge.src x.edge.tgt
  · intro _ _ _ p q
    exact GD.Restrict.Arrow.ext (congrArg Prod.fst q) (congrArg Prod.snd q) p
  · intro A x y h
    exact ⟨⟨y.1,y.2,x,congrArg Prod.fst h,congrArg Prod.snd h⟩,rfl,rfl⟩

variable [RelPicAPI R.p R.k]

lemma honey_pull {Y : Space R.k} {H : GD Y}
    [PerfectLocal R.p Y] [PerfectLocal R.p H.arr]
    {g : Y ⟶ X} (J : H.Map G g)
    {c : ℚ ⊗[ℤ] EPic G} (hc : honey (s.action e) (s.std e) = EPic.pullQ (downMap F) c) :
    honey ((s.pull J).action e) ((s.pull J).std e) =
      EPic.pullQ (downMap _) (EPic.pullQ J c) := by
  have p := congrArg (EPic.pullQ (changeMap F J)) hc
  rw [honey,map_smul,(s.margin (s.coat e)).near.symm.pull_relPic,
    ← EPic.pullQ_comp] at p
  rw [← EPic.pullQ_comp]; exact p

variable [Pollen R]

lemma vein (q : s.Scent (s.std e))
    {c : ℚ ⊗[ℤ] EPic G} (hc : honey (s.action e) (s.std e) = EPic.pullQ (downMap F) c) :
    ∃ v : Vein G (Sig s.b n), v.Valid ∧ v.horiz = RealCoeff.ratIn c ∧ v.sig = q.sig ∧
      ∀ (A : ValEnv R.k) [PerfectRing A.R R.p] (x : canopy f A.R),
        ∃ t : ((s.action e).pair (s.std e) x).Price
            (v.sig (point ((down f).app x) ⊥)) (fun w => A.val (A.ι w)),
          t.budget.normal = v.pay A ((down f).app x) := by
  let Y σ := X.red {x | q.sig x ≤ σ}
  let H σ := G.restrict (Y σ).ι
  let J σ := G.restrictMap (Y σ).ι
  have stage σ : ∃ v : Notch (H σ), v.Valid ∧
      v.cls = EPicR.pull (J σ) (RealCoeff.ratIn c) ∧
      v.sec.nonvanishing = ptMap (Y σ).ι ⁻¹' {x | q.sig x = σ} ∧
      Costs (s.pull (J σ)) e σ v := by
    have : PerfectLocal R.p (Y σ).space := PerfectLocal.red _ (q.closed σ)
    have := restricted (G := G) (Y σ).ι
    let s' := s.pull (J σ)
    obtain ⟨r⟩ := s'.scent (s'.coat e)
    obtain ⟨v,hb,cost,nv,price⟩ := r.stamp σ (fun y => by
      rw [← q.pull_std]
      exact (range_red _).subset (Set.mem_range_self y)) (honey_pull _ hc)
    refine ⟨v,hb,cost.trans (RealCoeff.ratIn_baseChange _ _), ?_,price⟩
    rw [nv]
    ext y
    exact eq_iff_iff.mp (congrArg (· = σ) (q.pull_std (J σ) r y).symm)
  choose a ok cl nv price using stage
  let v : Vein G (Sig s.b n) := ⟨q.sig, RealCoeff.ratIn c, fun σ _ => a σ⟩
  have hv : v.Valid :=
    ⟨RealCoeff.rational_ratIn c, Set.toFinite _,
      fun σ _ => q.closed σ, fun σ _ => q.stable (Set.Iic σ),
      fun σ _ => ok σ, fun σ _ => cl σ, fun σ _ => nv σ⟩
  refine ⟨v,hv,rfl,rfl,?_⟩
  intro A _ x
  let w := (down f).app x
  let σ := v.sig (point w ⊥)
  let u : (Y σ).space A.R := ⟨w,hv.mem A w rfl⟩
  let y : canopy ((Y σ).ι ≫ f) A.R := ⟨(u,x.val.2),x.property⟩
  rw [v.pay_eq _ ((down f).app x) σ (Set.mem_range_self _) u rfl rfl]
  exact price σ A y (by rw [nv,Set.mem_preimage,ptMap_point]; rfl)

end Sap.Scent

public theorem mintAPI [Pollen R] [RelPicAPI R.p R.k]
    [∀ (S : Shape R) l, PerfectLocal R.p (S.atlas l)]
    [∀ (S : Shape R) l, PerfectLocal R.p (S.gd l).arr] :
    MintAPI R := by
  intro S X G _ _ l n D b w f F z c hb large lvl bound cost
  let s : Sap F n Unit :=
    { D := D, σ := 1, fix := fun _ => rfl, z := z, b := b, w := w,
      room := hb, large := by omega, level := lvl, bound := bound }
  obtain ⟨q⟩ := s.scent (s.coat ())
  obtain ⟨v,ok,cls,eq,pay⟩ := q.vein (c:=c) (by rw [honey,s.back_std]; exact cost)
  exact ⟨v,ok,cls,
    { margin := (s.margin (s.coat ())).point
      sig := fun x => (q.field x _).mpr (by rw [eq])
      price := fun A _ => pay A }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

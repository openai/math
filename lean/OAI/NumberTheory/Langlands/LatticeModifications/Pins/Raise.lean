module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Redemption
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Expansion
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Redeem
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Plain
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.ModelProperties
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Raising a banner

Consume an expanded nova; use the first stock for tagging,
and the second for the encompassing action. Expose via a
weft.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open CategoryTheory.Langlands

open scoped Ac
open Slots Probability.Langlands.Amal WireSys Amplifier

variable {A B : Ac.{0}} [Abel A] [Abel B] [Tensor A] [Tensor B]
    [Measured A] [Measured B] [TensorMeasured A] [TensorMeasured B]
    {Λ : Type} {j : TFun A B} {x : Tuple Λ B} {y : Tuple Λ A}
    {S : Store.{0}} {D : ChartBook S} {K : PackOn D A}
    {W : Stock A S} (G : (ofCategory A).Amplifier K W.sys)
    (full : G.Full) (dance : G.Dances (.id S) W.ctrl.storage)

section
variable {κ : Type} {Z : Stock A ((store κ).tandem S)}
    {E : Stock A (store κ)} {F : E.sys.Amplifier K Z.sys}

include dance full in
private theorem emb_move (c : F.Concert) (v : (ofCategory A).Emb E.sys)
    (n m) {X} (p : W.sys.pred X) :
    Z.slide (n,m) (full.liftEmb F v p) = full.liftEmb F v (W.slide m p) := by
  obtain ⟨i,p,rfl⟩ := full p
  obtain ⟨s,h⟩ := D.exists_sends m i
  have hv : E.slide n (v p) = v p :=
    (free_cat p).app_unique ((E.slide n).comp v.toHom) v.toHom

  have hu : W.slide m (G.close i p) = _ := dance.equiv h p
  rw [hu, liftEmb_close, liftEmb_close, c n h, hv, PackOn.relocate, PackOn.relocate, v.app_map]

omit [Abel A] [Measured A] [TensorMeasured A] in
private theorem perm_move (f : F.Full) (c : F.Concert)
    (r : E.port.Emb E.port) (n m)
    (hr : ∀ {X} (p : E.sys.pred X), r (E.slide n p) = E.slide n (r p))
    {X} (p : Z.sys.pred X) :
    f.liftEmb F r (Z.slide (n,m) p) = Z.slide (n,m) (f.liftEmb F r p) := by
  obtain ⟨i,q,rfl⟩ := f p
  obtain ⟨s,h⟩ := D.exists_sends m i
  rw [c n h,liftEmb_close,liftEmb_close,c n h,PackOn.relocate,r.app_map, hr]; rfl

end

variable {C R : Ac.{0}} [Tensor C] [Abel R] [Tensor R] [Measured R]
    [TensorMeasured R] {J : TFun A C} {i : TFun C R}

include dance full

private theorem assemble [Reamp.{0}]
    {k : Nova j x y J i.wireSys} [k.U.CI] (red : Redemption)
    (free : i.wireSys.Free)
    {L : PackOn (book (Color i.wireSys)) C} (wheel : Wheel L)
    {E : Stock C (store (Color i.wireSys))}
    (H : i.wireSys.Amplifier L E.sys)
    (h : H.Full) (d : H.Dances (.id _) E.ctrl.storage)
    {Z : Stock A ((store (Color i.wireSys)).tandem S)} [Z.Sound]
    (F : (E.pull J).sys.Amplifier K Z.sys) (f : F.Full) (c : F.Concert) :
    Nonempty (Banner j x G) := by
  obtain ⟨r,b,r1,rm,rs,slot,tag⟩ := wind H wheel h d free k
  obtain ⟨v⟩ := from_plain (P := i.wireSys) J (fun _ _ => k.base)
  let u : (ofCategory A).Emb (E.pull J).sys := (H.base.pull J).comp v
  let perm σ : Z.port.Emb Z.port := f.liftEmb F (r σ)
  change Λ → (E.pull J).sys.pred (fork A) at b
  have test σ :
      ∃ g : Λ → Z.arr (tUnit A) (tUnit A),
        (∀ l, F.base (r σ (b l)) = Z.F.graphSb (g l)) ∧
        ∀ {I : Type} [Fintype I] (w : I → List Λ) {X Y : A} (v : I → Mor X Y),
          (len Z.C).rk (play Z.A g w v) = (len B).rk (x.test j w v) := by
    obtain ⟨g,m,t⟩ := (tag σ).test Z.port.ten F.base.toHom F.base.app_cyl (by
      intro X p
      exact Eq.trans (by
        have e := Z.port.rk_tag (F.base p)
        rw [Stock.Sound.unit,div_one] at e
        exact e.symm) (F.base.rk_app p))
    exact ⟨g,m,fun w _ _ v => (t w v).trans (k.test ..)⟩
  choose z graph tests using test
  have orbit σ l : (perm σ).map (z 1 l) = z σ l := by
    apply Z.F.graphSb_inj.mp
    rw [← (perm σ).graph]
    change f.liftEmb F (r σ) (Z.F.graphSb (z 1 l)) = _
    rw [← graph, r1, liftEmb_base,graph]

  refine ⟨{
    y := y
    len_y := k.len_y
    test_y := k.test_y
    κ := _
    Z := Z
    sound := inferInstance
    emb := full.liftEmb F u
    emb_move := emb_move G full dance c u
    perm := perm
    perm_one := by
      intro X p
      obtain ⟨t,p,rfl⟩ := f p
      unfold perm
      rw [liftEmb_close,r1]
    perm_mul := by
      intro σ τ X p
      obtain ⟨t,p,rfl⟩ := f p
      simp only [perm,liftEmb_close,rm]
    perm_move := fun σ g m => perm_move f c _ _ _ (rs σ g)
    fix := by
      intro σ X p
      obtain ⟨t,p,rfl⟩ := full p
      have m : r σ (u p) = u p :=
        (free_cat p).app_unique ((r σ).toHom.comp u.toHom) u.toHom
      unfold perm
      rw [liftEmb_close,liftEmb_close,m]
    z := z 1
    test := by simpa only [orbit] using tests
    slot := by
      intro σ
      obtain ⟨a,ha⟩ := slot σ
      refine ⟨a, fun l => ?_⟩
      rw [orbit, ← TensorPP.Controller.supports_graph_iff, ← graph]
      rintro ⟨m,n⟩ ⟨o,p⟩ hmn
      change Z.slide (m,n) _ = Z.slide (o,p) _
      rw [c.base,c.base]
      exact congrArg _ (ha l (Store.tandem_agree.mp hmn).1)
    exposure := ?_
  }⟩
  intro T Q _ N d hd
  simp only [orbit]
  obtain ⟨_,_,_,_,_,w,l⟩ := rolling free k h
  refine red full f c u w z ?_ Q N d hd
  intro σ
  obtain ⟨_,h⟩ := l _ _ (tag σ)
  exact ⟨_,_,graph σ,h⟩

private theorem create [AmpSolo] [Reamp.{0}] [Slots.Kit.{0,0}] [QLinear C]
    {k : Nova j x y J i.wireSys} [k.U.CI] (red : Redemption)
    [i.wireSys.HasTransverse]
    (free : i.wireSys.Free) (rich : ∀ r, 0 ≤ r → ∃ X, len A X = r) :
    Nonempty (Banner j x G) := by
  let P := i.wireSys
  obtain ⟨L,h⟩ := Slots.Kit.exists_pack fun a : Color P => a.1
  have sm : L.Small P.mass := Slots.small L
      (fun e => P.mass_iso e) P.mass_tensor P.mass_unit
      fun x => (P.mass_iso (h x).some).trans x.1.2
  have cof : L.Cofinal P.mass := L.cofinal fun X hx =>
    ⟨_,⟨(h (⟨X,hx⟩,0)).some.symm⟩⟩
  obtain ⟨E,H,_,f,d⟩ := AmpSolo.stock P L sm cof
  obtain ⟨v⟩ := from_plain (P := P) J (fun _ _ => k.base)
  have ri r (hr : 0 ≤ r) : ∃ X, P.mass (J X) = r := by
    obtain ⟨X,h⟩ := rich r hr
    exact ⟨X, (v.mass_eq _).symm.trans ((mass_ofCategory _ _).trans h)⟩
  obtain ⟨Z,F,_,g,c⟩ := concerto H f d cof J (ri · ·) K
    (fun _ => (v.mass_eq _).symm.trans (G.small _))
  exact assemble (k := k) G full dance red free (fun a => (h _).some) H f d F g c

omit dance full

public theorem bannerAPI_of [AmpSolo] [Reamp.{0}] [Slots.Kit.{0,0}]
    [RankQuotients.{0}] [Transverse.ApproxAPI] [TensorLawAPI] [HasWireRealizations.{0}] :
    BannerAPI := by
  constructor
  intro A B _ _ _ _ _ _ _ _ _ rich Λ j x s S D K W G full dance
  obtain ⟨_,C,_,J,P,k,free,_,_,_⟩ := expand rich s
  have : QLinear C := J.qLinear_target
  obtain ⟨_,_,_,_,_,_,k',free',_,_⟩ := k.realize free
  exact create (k := k') G full dance redeem free' rich

end OAI.NumberTheory.Langlands.LatticeModifications.Pins

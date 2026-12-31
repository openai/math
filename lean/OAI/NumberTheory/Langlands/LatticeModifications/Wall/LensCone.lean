module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.Eye
public import OAI.NumberTheory.Langlands.AG.Spread
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensDimAPI.LensDim
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
import OAI.NumberTheory.Langlands.AG.GD.Composition
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Existence of an action on a cartesian stage. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Langlands.AG _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {G : GD X} {H : GD Y} {f : X ⟶ Y} {F : G.Map H f}

public lemma actionable (h : F.Cart) : Nonempty (H.Action f) := by
  have lift {A} (b : H.arr A) (x : X A) (e : H.src.app b = f.app x) :
      ∃ a, F.arr.app a = b ∧ G.src.app a = x := h.sq.exists_app _ _ e
  choose a map src using @lift
  refine ⟨{ act := fun b x e => G.tgt.app (a b x e)
            app_act := ?_
            act_map := ?_
            act_id := ?_
            act_comp := ?_ }⟩
  · intro A b x e
    rw [← F.tgt, map]
  · intro A B g b x e
    rw [← G.tgt.naturality]
    exact congrArg _ (h.sq.app_ext (by rw [map, F.arr.naturality, map])
      (by rw [src, G.src.naturality, src]))
  · intro A y x e
    rw [H.src_id] at e
    subst y
    exact (congrArg G.tgt.app (h.sq.app_ext (by rw [map, F.map_id])
      (by rw [src, G.src_id]))).trans (G.tgt_id x)
  · intro A b c x i e
    have t : H.src.app c = f.app (G.tgt.app (a b x e)) := by rw [← F.tgt, map, i]
    have s : G.tgt.app (a b x e) = G.src.app (a c _ t) := (src ..).symm
    refine (congrArg G.tgt.app (h.sq.app_ext ?_ ?_)).trans (G.tgt_comp _ _ s)
    · rw [map, F.comp]
      exact (H.comp_congr (map ..) (map ..)).symm
    · rw [src, G.src_comp, src]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-! An irreducible stage simultaneously seeing all points in a fixed finite fibre. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space Cup

variable {k : Type} [Field k] {Y X W Z : Space k}
  {H : GD Y} {I : GD Z} {f : X ⟶ Y} {g : Z ⟶ Y}
  {d : ℤ}

structure SpotLens (F : I.Map H g) (A : H.Action f) (p : Z ⟶ X) : Prop where
  proper : PQPProper p
  over : p ≫ f = g
  slide (a : I.arr (baseAlg k)) :
    ∃ h, p.app (I.tgt.app a) = A.act (F.arr.app a) (p.app (I.src.app a)) h

variable [ChartDimAPI k] {A : H.Action f}

lemma SpotLens.pre {F : I.Map H g} {p : Z ⟶ X} (h : SpotLens F A p)
    {m : W ⟶ Z} {G : GD W} (M : G.Map I m) (hm : PQPProper m) :
    SpotLens (M.trans F) A (m ≫ p) where
  proper := hm.comp h.proper
  over := by rw [Category.assoc, h.over]
  slide a := by
    have q := h.slide (M.arr.app a)
    rw [M.tgt, M.src] at q
    exact q

variable [LensDimAPI k] (hx : Charted X) (hy : Charted Y)
  (hp : PQPProper f) (hd : DimLE X d) (hn : RatFin f)

include hx hy hp hd hn

private lemma spotCone (A : H.Action f) (y : Y (baseAlg k)) (hne : Nonempty (Rf f y))
    (s : Finset (Rf f y)) :
    ∃ (Z : Space k) (I : GD Z) (g : Z ⟶ Y) (F : I.Map H g) (z : Z (baseAlg k)),
      Cart F ∧ Charted Z ∧ PQPProper g ∧ DimLE Z d ∧ g.app z = y ∧
      ∀ x ∈ s, ∃ p, SpotLens F A p ∧ p.app z = x.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := hne
    exact ⟨_, _, _, _, x, .action A, hx, hp, hd, x.prop, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨Z,I,g,F,z,hc,hz,hg,hzd,he,hl⟩ := ih
    let w : pb f g (baseAlg k) := ⟨(x,z),x.prop.trans he.symm⟩
    have sq := pb.isPullback f g
    have hw := hx.pullback hz hy sq
    have ht := hp.base sq
    refine ⟨_,_,_,_,w, (Cart.action (A.pull F)).trans hc, hw, ht.comp hg,
      LensDimAPI.lift hw hz hzd ht (hn.base sq), he, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | h
    · refine ⟨pb.fst .., ⟨hg.base sq.flip, sq.w, fun a => ⟨?_,rfl⟩⟩,rfl⟩
      -- Lift condition
      rw [((A.pull F).map.trans F).src, ← sq.w]
      rfl
    · obtain ⟨p,hp,e⟩ := hl v h
      exact ⟨_,hp.pre _ ht,e⟩

lemma lensCone [IsAlgClosed k] (A : H.Action f) (hh : H.Fresh)
    (y : Y (baseAlg k)) (hne : Nonempty (Rf f y)) :
    ∃ (Z : Space k) (I : GD Z) (g : Z ⟶ Y) (F : I.Map H g) (z : Z (baseAlg k)),
      Cart F ∧ Charted Z ∧ PQPProper g ∧ DimLE Z d ∧ IrreducibleSpace Z.Pt ∧
      g.app z = y ∧ ∀ x : Rf f y, ∃ p, SpotLens F A p ∧ p.app z = x.val := by
  have := hn y
  let := Fintype.ofFinite (Rf f y)
  obtain ⟨Z,I,g,F,z,hc,hz,hg,hzd,he,hl⟩ := spotCone hx hy hp hd hn A y hne Finset.univ
  let s := I.hull {ratPt z}
  have hs : IsClosed s := I.isClosed_hull _
  have hI := hc.fresh hh
  have hm := cart_red hz hI.toAiry hs (I.stable_hull _)
  have hj := hz.red_closed hs
  have ht := hz.red hs.isLocallyClosed
  have hr := PQPProper.of_closedImm ht hz hj
  obtain ⟨v,hv⟩ := ht.exists_ratPt_lift hz (y := z) (f := (Z.red s).ι)
    (by rw [range_red]; exact I.mem_hull_singleton _)
  refine ⟨_,_,_,_,v,hm.trans hc,ht,hr.comp hg,(Slim.of_dim hzd _).dim_red hz hs,?_,
    by rw [comp_app,hv,he],fun x => ?_⟩
  · exact spread_irred hj.pt.isInducing (by rw [range_red]; exact hI.hull_irred hz isIrreducible_singleton)
  · obtain ⟨_,hp,e⟩ := hl x (Finset.mem_univ _)
    exact ⟨_,hp.pre _ hr,by rw [comp_app,hv,e]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! Summing all projections out of the lens. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

variable {k : Type} [Field k] {Y X Z : Space k}
  {H : GD Y} {I : GD Z} {f : X ⟶ Y} {g : Z ⟶ Y}
  {F : I.Map H g} {A : H.Action f}
  {z : Z (baseAlg k)} {y : Y (baseAlg k)}
  {p : Rf f y → (Z ⟶ X)}
  (hz : g.app z = y)
  (hl : ∀ i, SpotLens F A (p i))
  (he : ∀ i, (p i).app z = i.val)

include hz hl he

private lemma seen (t : Z (baseAlg k))
    (hc : ∃ a, I.Edge a z t)
    (x : X (baseAlg k)) (hx : f.app x = g.app t) :
    ∃! i, (p i).app t = x := by
  obtain ⟨a,ha⟩ := hc
  have hb := ha.push F
  let b := F.arr.app a
  have hx' : H.src.app (H.inv.app b) = f.app x := by rw [H.src_inv,hx,hb.tgt]
  let i : Rf f y := ⟨A.act _ x hx', by rw [A.app_act,H.tgt_inv,hb.src,hz]⟩
  refine ⟨i,?_,fun j hj => ?_⟩
  · have e := (hl i).slide a
    rw [ha.src,ha.tgt,he] at e
    obtain ⟨h,e⟩ := e
    have h' := A.act_comp (H.inv.app b) b x (H.tgt_inv _) hx'
    refine (e.trans h'.symm).trans ((A.act_congr (H.inv_comp ..) rfl).trans (A.act_id _ _ ?_))
    rw [H.src_id,hx,hb.tgt]
  · have e := (hl j).slide a
    rw [ha.src,ha.tgt,he,hj] at e
    obtain ⟨h,e⟩ := e
    refine Subtype.ext ((A.act_congr rfl e).trans (A.inv_act (h' := ?_))).symm
    rw [H.src_inv,A.app_act]

lemma lensSum [Finite (Rf f y)] (hn : RatFin g)
    (x : X (baseAlg k))
    (hc : ∀ t, g.app t = f.app x → ∃ a, I.Edge a z t)
    (v : ℚ) (w : Z (baseAlg k) → ℚ)
    (h : ∀ i, v = ∑ᶠ t : Rf (p i) x, w t) :
    Nat.card (Rf f y) * v = ∑ᶠ t : Rf g (f.app x), w t := by
  have e {i} {t} (a : (p i).app t = x) : g.app t = f.app x := by
    rw [← (hl i).over,comp_app,a]
  let r : (Σ i, Rf (p i) x) ≃ Rf g (f.app x) := Equiv.ofBijective
    (fun s => ⟨s.2,e s.2.prop⟩) (by
      constructor
      · rintro ⟨i,t,ht⟩ ⟨j,u,hu⟩ a
        have : t = u := congrArg Subtype.val a
        subst u
        have : i = j :=
          (seen hz hl he t (hc _ (e ht)) x (e ht).symm).unique ht hu
        subst j
        rfl
      · rintro ⟨t,ht⟩
        obtain ⟨i,h,_⟩ := seen hz hl he t (hc _ ht) x ht.symm
        exact ⟨⟨i,t,h⟩,rfl⟩)
  have hf (i) : Finite (Rf (p i) x) := RatFin.of_comp ((hl i).over.symm ▸ hn) x
  have := hn (f.app x)
  let := Fintype.ofFinite (Rf f y)
  let := Fintype.ofFinite (Rf g (f.app x))
  let ft (i) := Fintype.ofFinite (Rf (p i) x)
  rw [finsum_eq_sum_of_fintype,← Equiv.sum_comp r,Fintype.sum_sigma]
  calc
    _ = ∑ _ : Rf f y, v := by simp [Nat.card_eq_fintype_card]
    _ = _ := Finset.sum_congr rfl fun i _ => (h i).trans (finsum_eq_sum_of_fintype _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

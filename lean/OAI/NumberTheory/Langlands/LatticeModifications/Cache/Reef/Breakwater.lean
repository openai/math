module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Flint
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Surf and stones

Pack the uniformly priced operations. Use their cloth-level comparison
with the original operations after the fixture restriction (`Regatta`),
overlap on rows, and spread and sewing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission DG _root_.CategoryTheory Seawall Drape Probe Filter

set_option autoImplicit false


section
variable {M T : Type} [SmallCategory T]
    {X Y Z : DGCat.{0}}
    {I : Type} {A : Machine I} {G : Grove A} {x : G.graph.Rep X.Obj}

private lemma spreads (n : Nick M X Y) (q : T ⥤ Y.Obj ⥤ Z.Obj)
    [∀ i, (q.obj i).Additive] (l) :
    Spreads G x (n.sheet x q) l :=
  ⟨⟨n.sheetRoot x q⟩,fun e h => n.sheet_holds x q l e h.1⟩

private lemma stretch {J : Graph} {j : J.Map G.graph} (fixture : Fixture G x j)
    {a a' b : Cloth G.graph T M Z} {l}
    (e : a.Equal a') (sa : Spreads G x a' l) (sb : Spreads G x b l)
    (m : (a.pre j).Match (b.pre j) l) :
    a.Match b l :=
  (e.match l).trans (Cloth.spread sa.root.some sb.root.some j fixture.resolves
    (fun f => Bolted G x f) fixture.zigzag
    (fun f h => ⟨h.1,sa.holds f h,sb.holds f h⟩)
    (((e.pre j).symm.match l).trans m))

private lemma align {L : Type} {W : UFrame L} {D : L → DGCat.{0}} [∀ i, Stable (D i)]
    {K : BUP W D} (k : K.Afloat)
    {J : Graph} {j : J.Map G.graph} (fixture : Fixture G x j)
    {H : L → Graph} {d : ∀ i, J.Dap (H i)}
    (total : Graph.Dap.Total W.f d)
    {a a' : Cloth G.graph T M K.cat} {l}
    {p : L → Prop} {w : ∀ i, p i → Cloth (H i) T M (D i)}
    {w' : ∀ i, True → Cloth (H i) T M (D i)}
    (left : Nonempty (Regatta d (a.pre j) w l))
    (e : a.Equal a') (sa : Spreads G x a' l)
    (f : X ⟶ Y) {n : Nick M Y Z} {q : T ⥤ Z.Obj ⥤ K.cat.Obj} [∀ i, (q.obj i).Additive]
    (right : Nonempty (Regatta d (n.sheet ((x.pre j).post f.h) q) w' l))
    (wet : ∀ᶠ i in W.f, ∀ h, (w i h).Equal (w' i trivial)) :
    a.Match ((n.pre f.rep).sheet x q) l := by
  refine stretch fixture e sa (spreads _ _ _) ?_
  rw [Nick.sheet_pre]
  exact Regatta.patch k total left.some right.some (wet.mono fun i h u _ => h u)

private lemma bound [Stable X] [Stable Y] {P Q} {c} {n : Nick M X Y}
    (h : Tolled P Q c n) :
    Bound P Q n :=
  ⟨h.1.bounded.of_iso (DMap.hMk _),h.2.bounded.of_iso (DMap.hMk _)⟩

private lemma diag_square {Y' X' : DGCat.{0}} {J : DG.Shape}
    {a : Nick M X (J ⤇ Y)} {b : Nick M X' (J ⤇ Y')}
    {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : Nonempty (a.post (g.rep.post J) ≅ b.pre f.rep)) :
    a.Square b f (g.diag J) := by
  have : DMap.mk (g.rep.post J) = g.diag J := by
    rw [← DMap.diag_mk,DMap.mk_rep]
  exact ⟨a.postChange
    (DMap.isoOfEq ((DMap.mk_rep _).trans this.symm)) ≪≫ h.some⟩

private lemma sparse_nick {C D : I → DGCat.{0}} [∀ i, Stable (D i)] {p : I → Prop}
    (a : ∀ i, p i → Nick M (C i) (D i)) :
    ∃ w : ∀ i, Nick M (C i) (D i), ∀ i e, w i = a i e := by
  classical
  exact ⟨fun i => if h : p i then a i h else Trolley.blank _ _ _, fun _ e => dite_eq_left e⟩

end

namespace Harbor

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable {π : (W.bind Z).Reindex U} {h : Perch x U F G m}
variable {t : Trolley h M} {r : ∀ i, Trolley (slice π h i) M}

variable {s : ℕ → ℕ} [RoofLaw] [BUP.Law]
    (g : Harbor t r s)

set_option backward.isDefEq.lazyProjDelta false -- for speed through aliases

include g

private theorem swing {d} (ray : RayOK s F d) (due : DueS r d) : Swung t r d := by
  let := g.ci
  obtain ⟨z,hz,y,hy,fee⟩ := due
  have k := g.fairX z hz
  have l := g.fairY y hy
  obtain ⟨p,a,q,σ,zero,large,good,fat,spread,left⟩ := g.boardS d ray
  obtain ⟨w,hw⟩ := sparse_nick (fun i e => (r i).rack.SOn (q i e).arm)
  have cost u : ∃ c, ∀ᶠ i in W.f, Tolled (priceX π h z i) (priceY π h y i) c
      (port (w i) (corner d.degree u)) := by
    obtain ⟨c,hc⟩ := fee u
    refine ⟨c,?_⟩
    filter_upwards [large,hc] with i e h
    rw [hw i e,port_tune]
    exact h _ (tuned _ _)
  obtain ⟨n,⟨o⟩⟩ := ship k.matchesNow l.matchesNow (Ports.corner l.matchesNow) cost
  have b : LineBound k.matchesNow.fare l.matchesNow.fare n := by
    refine lineBound.mpr fun u => ?_
    obtain ⟨c,hc⟩ := cost u
    exact bound (o.tolled k.matchesNow l.matchesNow hc)
  have : ∀ x, ((panel ℚ d.degree (tankY π h).cat).obj x).Additive :=
    fun x => inferInstanceAs (dot (tankY π h).cat d.degree x.level).h.Additive
  have match' := align ⟨l.matchesNow.valid,l.matchesNow.thin⟩ g.fixture g.inlet.total left
    (Cloth.Equal.refl _) spread (fx π h) (o.line g.inlet _) (by
      filter_upwards [g.safe] with i ok e
      change ((r i).SPlane (q i e)).Equal ((w i).sheet _ _)
      rw [hw i e]
      exact ok.1.sewn.planeS ok.2 _)
  obtain ⟨safe,iso⟩ := g.woven.sewn.tieS p zero ray.pos (fy π h) (n.pre (fx π h).rep)
    hz hy l.complete l.display (b.pre k.display.mapBounded) good fat match'.some
  exact ⟨safe,p,w,n,o.path,
    large.mono (fun i e => ⟨q i e,(hw i e).symm⟩),
    diag_square iso,o.dry,o.wet⟩

theorem ready [DockLaw] [PebbleLaw] : Ready t r s where
  swing _ ray due := g.swing ray due
  static _ ray due _ _ ha := by
    obtain ⟨_,v⟩ := g.valid
    exact (g.swing ray due).stone v ha
  tap p D z y c safe hot hz hy wet := by
    let := g.ci
    let u i := ∃ q ∈ D i, Retook π p i q ∧ (r i).HotY q ∧
      Tolled (priceX π h z i) (priceX π h y i) c ((r i).rack.T q)
    choose f hf using fun i (e : u i) => e
    have k := g.fairX z hz
    have l := g.fairX y hy
    obtain ⟨a,sub,σ,_,good,fat,left⟩ := g.boardT p hot u wet f
      (fun i e => ⟨(hf i e).2.1,(hf i e).2.2.1⟩)
    obtain ⟨w,hw⟩ := sparse_nick (fun i e => (r i).rack.T (f i e))
    have cost : ∀ᶠ i in W.f, Tolled (priceX π h z i) (priceX π h y i) c (w i) :=
      wet.mono fun i e => by rw [hw i e]; exact (hf i e).2.2.2
    obtain ⟨n,r',toll,dry,over,right⟩ := raft k.matchesNow l.matchesNow cost g.inlet pointHigh
    have : ∀ x, ((point (tankX π h).cat).obj x).Additive :=
      fun _ => inferInstanceAs (𝟭 (tankX π h).cat.Obj).Additive
    have match' := align ⟨l.matchesNow.valid,l.matchesNow.thin⟩ g.fixture g.inlet.total left
      (g.woven.postT safe hot (fx π h)) (spreads _ _ _)
      (fx π h) (q := point _) right (by
        filter_upwards [g.safe] with i ok e
        rw [hw i (sub i e)]
        exact ok.1.sewn.planeT ok.2 _ (hf _ _).2.2.1)
    exact ⟨n,r',g.woven.sewn.tieT safe p hot (fx π h) (n.pre (fx π h).rep)
      hz hy l.complete l.display ((bound toll).pre k.display.mapBounded) good fat match'.some,
      dry,wet.mono fun i e => ⟨_,⟨_,(hf i e).1,(hw i e).symm⟩,over i⟩⟩

omit g [BUP.Law] in
theorem ready_congr {r' : ∀ i, Trolley (slice π h i) M} (ok : Ready t r s)
    (e : ∀ᶠ i in W.f, r i = r' i) : Ready t r' s := by
  have back {d} (h : DueS r' d) : DueS r d := by
    obtain ⟨x,hx,y,hy,p⟩ := h
    refine ⟨x,hx,y,hy,fun u => ?_⟩
    obtain ⟨c,h⟩ := p u
    exact ⟨c,(e.and h).mono fun i ⟨a,b⟩ => by rw [a]; exact b⟩
  constructor
  · intro d x y
    obtain ⟨s,p,k,a,b,h,m⟩ := ok.swing d x (back y)
    exact ⟨s,p,k,a,b,(e.and h).mono (fun i ⟨a,b⟩ => by simpa only [a] using b),m⟩
  · intro d x y u p t
    obtain ⟨a,b,c,d,h⟩ := ok.static d x (back y) u p t
    exact ⟨a,b,c,d,(e.and h).mono fun i ⟨a,b⟩ => by simpa only [a] using b⟩
  · intro p D z y c s h x g m
    obtain ⟨a,b,c,d,h⟩ := ok.tap p D z y c s h x g
      ((e.and m).mono fun i ⟨a,b⟩ => by rw [a]; exact b)
    exact ⟨a,b,c,d,(e.and h).mono fun i ⟨a,b⟩ => by simpa only [a] using b⟩

end Harbor
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef

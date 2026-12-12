module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Regularity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Lefschetz.Support
import OAI.NumberTheory.Transcendence.Lefschetz.ProbeRetract
import OAI.NumberTheory.Transcendence.Lefschetz.Union
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Weight filtration

* Disk stability by stiffness + unions.
* For constancy of W in disk markings, restricting classes to
  any path between the points, use a retraction of pairs from the path
  probe to each fiber and the topological Leray weight criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory Betti Set Topology Function

section Exhaust
open Cell

variable {J : Type*} [Category* J] {X : Cell J}
  (k : Type) [Field k] (i : ℤ)

private lemma union_bij
    {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G F : J ⥤ TopCat.{0}} {D : ι → J ⥤ TopCat.{0}}
    {inc : ∀ a, D a ⟶ F} {step : ∀ a b, a ≤ b → (D a ⟶ D b)}
    (u : X.IsUnion inc step) (f : G ⟶ F) (g : ∀ a, G ⟶ D a)
    (comm : ∀ a, g a ≫ inc a = f)
    (comm' : ∀ a b h, g a ≫ step a b h = g b)
    (bij : ∀ a, Bijective (X.natS k i (g a))) :
    Bijective (X.natS k i f) := by
  constructor
  · exact fun x y e => u.ext fun a => (bij a).injective (by
      simpa only [← natS_comp_apply, comm] using e)
  · intro y
    choose x e using fun a => (bij a).surjective y
    obtain ⟨s,hs⟩ := u.glue x (fun a b h => (bij a).injective (by
      rw [← natS_comp_apply, comm', e, e]))
    obtain ⟨a⟩ := ‹Nonempty ι›
    exact ⟨s, by rw [← comm a, natS_comp_apply, hs, e]⟩

open SpaceOver

variable {T B : Type} [TopologicalSpace T] [T2Space T] [TopologicalSpace B]
  {D : J ⥤ SpaceOver B}

-- See Lefschetz/Support, CanMove.bijective_res
private lemma exhaust
    {p : C(T,B)} (stiff : X.Stiff D p)
    (t : T) (h : Support.ExhaustiblyCollapses t)
    {b : B} (eq : p t = b) :
    Bijective (X.evS D k i p t eq) := by
  let A := {l : Set T // IsCompact l ∧ ∃ h : t ∈ l, Collapses (⟨t,h⟩ : l)}
  have lift (s) (hs : IsCompact s) : ∃ a : A, s ⊆ a.1 := by
    obtain ⟨l,m,sub,c,r⟩ := h s hs
    exact ⟨⟨l,c,m,r⟩,sub⟩
  have : Nonempty A := ⟨(lift ∅ isCompact_empty).choose⟩
  have : IsDirectedOrder A := ⟨fun i j => by
    obtain ⟨l,h⟩ := lift _ (i.2.1.union j.2.1)
    exact ⟨l,subset_union_left.trans h,subset_union_right.trans h⟩⟩
  let q (a : A) := p.comp (subVal a.val)
  let inc (a : A) := D.whiskerLeft (probeMap (q a) p (subVal a.val) (fun _ => rfl))
  let step (a b : A) (h : a ≤ b) :=
    D.whiskerLeft (probeMap (q a) (q b) (.inclusion h) (fun _ => rfl))
  have cart (a : A) (j : J) :
      TopCart ((inc a).app j) ((D.obj j).probeπ (q a)) ((D.obj j).probeπ p) (subVal a.val) :=
    (D.obj j).topCart_probeMap _ _ _ (fun _ => rfl)
  have u : X.IsUnion inc step := by
    refine ⟨fun a j => (cart a _).isEmbedding_f .subtypeVal, fun _ _ _ => rfl, ?_⟩
    intro j s hs
    obtain ⟨a,ha⟩ := lift _ (hs.image ((D.obj (X.X j)).probeπ p).continuous)
    refine ⟨a, ?_⟩
    rw [(cart a _).range_f]
    exact fun x hx => ⟨⟨_,ha (mem_image_of_mem _ hx)⟩,rfl⟩
  refine union_bij k i u _ (fun a =>
    D.whiskerLeft (SpaceOver.ev (q a) ⟨t,a.2.2.choose⟩ eq)) (fun _ => rfl) (fun _ _ _ => rfl) ?_
  intro a
  have := isCompact_iff_compactSpace.mp a.2.1
  exact stiff.bijective k i (subVal a.val) _ a.2.2.choose_spec eq

theorem convex_bij {V : Set ℂ} {p : C(V,B)}
    (stiff : X.Stiff D p)
    (h : Convex ℝ V)
    (z : V) {b : B} (eq : p z = b) :
    Bijective (X.evS D k i p z eq) :=
  exhaust k i stiff z (.convex h z) eq

end Exhaust

namespace Weight

variable {i w : ℤ}

section
attribute [local irreducible] Geom.leray CxSh.sectionCx CxSh.god CxSh.Arrow.rg

private lemma geom
    {S T S' T' : Site} {A : CxSh S} {B : CxSh S'}
    {f : Geom S T} {g : Geom S' T'}
    (u : A.Arrow B) (p : Geom T' T)
    (e : p.comp g = f.comp u.base)
    {x} (h : f.LerayWeight A i w x) :
    g.LerayWeight B i w (u.rg.H i x) := by
  obtain ⟨y,hy⟩ := h
  let r := u.Rpush f g p e
  have h := CxSh.truncLE.mapsTo r (w-i)
  have c := congrArg CxSh.Arrow.rg (r.ι_restrict h)
  rw [CxSh.Arrow.rg_comp, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow, CxSh.Hom.rg_arrow] at c
  refine ⟨(r.restrict h).rg.H i y, Eq.trans ?_ (Cx.square_H_apply (u.leray e) x)⟩
  rw [← hy]
  exact Cx.square_H_apply c y

end

variable {U X V Y : Type} [TopologicalSpace U] [TopologicalSpace X]
  [TopologicalSpace V] [TopologicalSpace Y]

section
attribute [local irreducible] Geom.leray CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

/-- Criterion via Leray weights against an embedding into a bigger space;
defined even on probe totals (even if singular-sheaf zigzags aren't
invertible there). -/
def Via (j : C(U,X)) (w : ℤ) (x : cohom ℚ U i) : Prop :=
  ∃ y, ClassZig x y ∧
    (TopSite.map j).LerayWeight (CxSh.const _ (Cx.single 0 ℚ)) i w y

lemma Via.map {j : C(U,X)} {k : C(V,Y)}
    {x : cohom ℚ U i} (h : Via j w x)
    (f : C(V,U)) (g : C(Y,X)) (e : g.comp k = j.comp f) :
    Via k w (pullH ℚ f i x) := by
  obtain ⟨y,hz,h⟩ := h
  exact ⟨_, hz.pull f, geom (CxSh.Arrow.const (TopSite.map f) (.id _))
    (TopSite.map g)
    ((TopSite.map_comp g k).symm.trans
      ((congrArg _ e).trans (TopSite.map_comp j f))) h⟩

open AlgebraicGeometry Cell Geo in
lemma mem_iff [Mixed] {K : Type} [Field K] (s : K →+* ℂ) (B : SNC K)
    (x : (single B.U).HB (Sp.pt s) ℚ i) :
    x ∈ (single B.U).W s ℚ i w ↔ Via (B.j.an (Sp.pt s)) w (singleB _ _ _ _ x) := by
  constructor
  · intro h
    have hz := (zig_single_iff B.U x _).mp
      ((ZigComparison.zigs (single B.U) _ ℚ i).zig_betSh x)
    exact ⟨_,hz,(sn_single_mem_W s (algebraMap ℚ ℂ) i w B hz).mp h⟩
  · rintro ⟨_,hz,h⟩
    exact (sn_single_mem_W s (algebraMap ℚ ℂ) i w B hz).mpr h

end

attribute [local irreducible] Via

lemma criterion {j : C(U,X)} {k : C(V,Y)}
    (emb : IsEmbedding k)
    (f : C(V,U)) (g : C(Y,X)) (e : g.comp k = j.comp f)
    (inj : Injective (pullH ℚ f i))
    (r : C(X,Y)) (rg : r.comp g = .id _)
    (m : ∀ x : U, r (j x) ∈ range k)
    (x : cohom ℚ U i) :
    Via k w (pullH ℚ f i x) ↔ Via j w x := by
  choose a ha using m
  let l : C(U,V) := ⟨a,emb.continuous_iff.mpr
    ((r.comp j).continuous.congr (fun y => (ha y).symm))⟩
  have lf : l.comp f = .id _ :=
    ContinuousMap.ext fun y => emb.injective (by
      have eq : j (f y) = g (k y) := DFunLike.congr_fun e.symm y
      exact (ha _).trans (eq ▸ DFunLike.congr_fun rg (k y)))
  have back : pullH ℚ l i (pullH ℚ f i x) = x := by
    apply inj
    rw [← pullH_comp_apply, lf, pullH_id]; rfl
  exact ⟨fun h => back ▸ h.map l r (ContinuousMap.ext ha).symm,
    fun h => h.map f g e⟩

lemma iso {j : C(U,X)} {k : C(V,Y)} (emb : IsEmbedding k)
    (f : C(V,U)) (g : C(Y,X)) (e : g.comp k = j.comp f)
    (hf : IsHomeomorph f) (hg : IsHomeomorph g) (x : cohom ℚ U i) :
    Via k w (pullH ℚ f i x) ↔ Via j w x := by
  refine criterion emb f g e (pullH_bijective ℚ f hf i).injective
    (hg.homeomorph g).symm (ContinuousMap.ext fun y => (hg.homeomorph g).symm_apply_apply y)
    ?_ _
  intro y
  obtain ⟨z,rfl⟩ := hf.surjective y
  exact ⟨z,(hg.homeomorph g).eq_symm_apply.symm.mp (DFunLike.congr_fun e z)⟩

open SpaceOver

section

variable {B : Type} [TopologicalSpace B] {P Q : SpaceOver B}

structure Pairing (j : P ⟶ Q) : Prop where
  embedding : IsEmbedding j.hom
  proper : IsProperMap Q.π
  sep : IsSeparatedMap Q.π
  move : ∀ y, CanMove Q.π (range j.hom) y

variable {j : P ⟶ Q} (h : Pairing j)
  {T : Type} [TopologicalSpace T]
include h

lemma Pairing.rigid (p : C(T,B)) : P.Rigid p :=
  rigid_embedding_proof j h.embedding h.proper h.sep (fun y _ => h.move y)

lemma Pairing.probe [CompactSpace T] [T2Space T] (p : C(T,B))
    (t : T) (ht : Collapses t) {b : B} (e : p t = b) (x) :
    Via ((fiber b).map j).hom w (pullH ℚ ((SpaceOver.ev p t e).app P).hom i x) ↔
      Via ((probe p).map j).hom w x := by
  let u := SpaceOver.ev p t e
  obtain ⟨r,rg,m,-⟩ :=
    (Q.probe_retracts h.proper h.sep (range j.hom) p t ht (fun y _ => h.move y)).retraction
      (u.app Q).hom (Q.isEmbedding_ev p t e) (Q.range_ev p t e)
  have c := topCart_fiber_map j b
  refine criterion (c.isEmbedding_f h.embedding) _ (u.app Q).hom
    (congrArg TopCat.Hom.hom (u.naturality j))
    (((Pairing.rigid h p).qiso ℚ (.id T) t ht e i).injective)
    r rg (fun y => ?_) _
  rw [c.range_f]
  refine (m _).mpr ?_
  exact (topCart_probe_map j p).range_f.subset ⟨_,rfl⟩

end

end Weight

namespace Pair

open AlgebraicGeometry Cell Weight

variable {i w : ℤ} {S B : Scheme.{0}} {T : Type} [TopologicalSpace T]

def BW (X : SnPair S) (w : ℤ) {s : S.pt ℂ}
    (x : (single X.U).HB s ℚ i) : Prop :=
  Via (X.j.an s) w (singleB s ℚ i X.U x)

lemma bw_cart {s : S.pt ℂ} {b : B.pt ℂ} {u : S ⟶ B} (h : u.pt s = b)
    {X : SnPair B} {Y : SnPair S} (c : SnPair.Cart u Y X) (x) :
    BW Y w ((Along.singleCart c.U).pullB ℚ i h x) ↔ BW X w x := by
  have emb : IsEmbedding (Y.j.an s) :=
    (SpaceOver.topCart_fiber_map ((SFT.anOver S).map Y.j) s).isEmbedding_f
      Y.j.hom.isEmbedding_pt
  rw [BW, BW, Along.singleB_pullB_cart]
  exact Weight.iso emb _ _ (c.comm.an h) (c.U.isHomeomorph_an h)
    (c.bar.isHomeomorph_an h) _

variable [StiffGeometry] (X : SnPair S) (p : C(T,S.pt ℂ))

-- See Lefschetz/StiffGeometry
lemma pairing : Pairing ((SFT.anOver S).map X.j) where
  embedding := X.j.hom.isEmbedding_pt
  proper := StiffGeometry.proper X.bar.π
  sep := X.bar.π.isSeparatedMap_pt
  move y := by
    change CanMove X.bar.π.pt (range X.j.hom.pt) y
    let P (f : X.Label → Prop) := ∀ i, ¬ f i
    have e : range (X.j.hom.pt (A := ℂ)) =
        {y | P (fun i => y.support ∈ (X.D i).support)} := by
      rw [X.j.hom.range_pt_support]
      exact Set.ext (fun _ => X.range _)
    rw [e]
    exact (X.snc.sncAt _).canMove P

lemma stiff : (single X.U).Stiff (SFT.anOver S) p :=
  stiff_of_rigid (fun _ => (pairing X).rigid p)

lemma bw_compact [CompactSpace T] [T2Space T]
    (t : T) (ht : Collapses t) {b : S.pt ℂ} (e : p t = b) (x) :
    BW X w ((single X.U).evB ℚ i p t e x) ↔
      Via ((SFT.anProbe p).map X.j).hom w (singleS _ ℚ i X.U x) := by
  let τ := (SFT.anOver S).whiskerLeft (SpaceOver.ev p t e)
  have a : singleB _ _ _ _ ((single X.U).evB ℚ i p t e x) =
      pullH ℚ (τ.app X.U).hom i (singleS _ ℚ i X.U x) :=
    singleS_natS _ ℚ τ x
  rw [BW,a]
  exact (pairing X).probe p t ht e _

attribute [local irreducible] Via

lemma bw_path {t u : T} (h : Joined t u) {a b : S.pt ℂ} (e : p t = a) (f : p u = b)
    (x) :
    BW X w ((single X.U).evB ℚ i p t e x) ↔
      BW X w ((single X.U).evB ℚ i p u f x) := by
  obtain ⟨⟨q,rfl,rfl⟩⟩ := h
  change BW X w ((single X.U).evB ℚ i p (q 0) e x) ↔
    BW X w ((single X.U).evB ℚ i p (q 1) f x)
  rw [← evB_resB _ _ _ (p.comp q) p q (fun _ => rfl) 0 e,
    ← evB_resB _ _ _ (p.comp q) p q (fun _ => rfl) 1 f,
    bw_compact X _ _ (.interval _), bw_compact X _ _ (.interval _)]

variable {R : Type} [CommRing R]

omit [StiffGeometry] in
lemma weight [Geo.Mixed] (X : SNC R) {ρ : R →+* ℂ} {Y : SchFT ℂ}
    (c : SFT.Cart (Sp.map ρ) Y X.U) (x : (single X.U).HB (Sp.pt ρ) ℚ i) :
    (Along.singleCart c).pullB ℚ i (by simp) x ∈ (single Y).W (RingHom.id _) ℚ i w ↔
      BW X w x :=
  (mem_iff (RingHom.id _) (fiber X c) _).trans
    (bw_cart (s := Sp.pt (RingHom.id ℂ)) (w := w) (by simp) (fiberCart X c) x)

end Pair

open AlgebraicGeometry Cell

theorem Family.stiff [StiffGeometry] {d : ℕ} (F : Family qbar d)
    (g : F.Good) {T : Type} [TopologicalSpace T] (p : C(T,(Sp F.R).pt ℂ)) :
    F.cell.Stiff (SFT.anOver _) p := by
  obtain ⟨X,e⟩ := (good_iff _).mp g
  rw [cell, ← e]
  exact Pair.stiff X p

attribute [local irreducible] Pair.BW Cell.coh Cx.Hom.H evS

theorem Family.stable [StiffGeometry] [Geo.Mixed] {d : ℕ} (F : Family qbar d)
    (g : F.Good) {σ : qbar →+* ℂ} {U : Set ℂ}
    (cv : Convex ℝ U) (ne : U.Nonempty)
    (p : F.Probe σ U) :
    p.Stable := by
  have ev (z) : Bijective (p.ev z) :=
    convex_bij ℚ d (F.stiff g _) cv z (p.probe_spec z)
  refine ⟨ev,?_, ?_⟩
  · intro z Y c
    have h : (Sp.map (p.eval z)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (p.eval z) := by simp
    change Bijective ((Along.singleCart c).pullB ℚ d h ∘ p.ev z)
    exact ((Along.isCart_singleCart c).bijective_pullB ℚ d h).comp (ev z)
  obtain ⟨z⟩ : Nonempty U := ne.to_subtype
  have := cv.contractibleSpace ne
  intro w
  let c := F.space.cart (Sp.map (p.eval z))
  refine ⟨Submodule.comap (p.res z c) ((single _).W _ ℚ d w), fun t Y ct x => ?_⟩
  rw [Submodule.mem_comap]
  obtain ⟨q,nz,V,aff,sm⟩ := F
  obtain ⟨X,rfl⟩ := (good_iff V).mp g
  exact (Pair.weight X ct (p.ev t x)).trans
    ((Pair.bw_path X p.probe (PathConnectedSpace.joined t z)
      (p.probe_spec t) (p.probe_spec z) x).trans
      (Pair.weight X c (p.ev z x)).symm)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

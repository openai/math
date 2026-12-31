module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access
public import OAI.NumberTheory.Langlands.AG.GD.Pixel.Narrow
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Access at a starting cut -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space GD Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}

lemma root_act (s : Y.gd.Pixel) {A : R.Alg} (x : RootPt Y A) (P) (a h) :
    point x.pt P ∈ s.set ↔ point (x.act a h).pt P ∈ s.set := by
  let f : Y.gd.arr A := ⟨x.pt,Shape.Actor.lower le_top a,by rw [Y.input_zero]; exact h.lower _⟩
  have := s.stable (point f P)
  rw [ptMap_point,ptMap_point] at this
  exact this

lemma all_by_tip {k : Type} [CommRing k] {X : Space k} {s : Set X.Pt} (hs : IsClosed s)
    {A : CommAlgCat k} [IsDomain A] {x : X A} (h : point x ⊥ ∈ s) (P) :
    point x P ∈ s :=
  (((PrimeSpectrum.le_iff_specializes ⊥ P).mp bot_le).map (continuous_point x)).mem_closed hs h

lemma main_mem {K : CFF.FunctionField R.k} {T : Finset K.Places} (b : BG Y K T)
    {s : Y.gd.Pixel} (hb : point b.gen.pt ⊥ ∈ s.set) (P) :
    point b.main.pt P ∈ s.set := by
  apply all_by_tip s.closed
  rw [show b.gen.pt = Y.space.map (K.regGen _) b.main.pt from rfl,point_map] at hb
  have : primeMap (K.regGen ↑T) ⊥ = ⊥ := by
    ext x
    change x.val = 0 ↔ x = 0
    exact ⟨fun h => Subtype.ext h,by rintro rfl; rfl⟩
  rwa [this] at hb

/-- Predicates to be fulfilled using compact access.
We bundle existential data for the bank of auxiliary charts. -/
structure Tour (front back : Y.gd.Pixel) {A : R.Alg} (x : RootPt Y A)
    {D : Setting R} (r : Reading D O) (d : D.Stone)
    {Z : Space R.k} (j : Y.space ⟶ Z)
    {ι : Type*} {U : ι → Space R.k} (f : ∀ i, U i ⟶ Z) where
  K : CFF.FunctionField R.k
  T : Finset K.Places
  ne : T.Nonempty
  b : BG Y K T
  within : point b.gen.pt ⊥ ∈ front.set
  edge : point b.gen.pt ⊥ ∉ back.set
  event : d ∈ b.event r
  moving : Moving b
  w : K.Places
  good : w ∉ T
  p : K.Loc w ⟶ A
  actor : S.Actor ⊤ A
  fits : actor.Fits 0
  matches_bg : x.act actor fits = b.main.map (K.regLoc good ≫ p)
  i : ι
  y : U i (K.Reg T)
  renders : (f i).app y = j.app b.main.pt

namespace Hasse

open Langlands

variable [AccessAPI R] [NeZero O.level] (v : O.Valid) (hy : Charted Y.space)
variable {s : Y.gd.Pixel} {n : ℕ} (H : Hasse s n)
         (hH : H.Proper (S.overhead O.level))

def FinalPure : Prop :=
  ∀ i : Fin n, i.val + 1 = n → ∀ y : (H.step i).space.Pt,
    IsMin y → HasDim y (S.overhead O.level + 1)

variable {H} {i : Fin n}

include hH

omit [AccessAPI R] [NeZero O.level] in
lemma dim_penult (hi : i.val + 1 = n) : DimLE (H.step i).space (S.overhead O.level + 1) := by
  simpa only [Fin.val_castSucc,
    show S.overhead O.level + n - i.val = S.overhead O.level + 1 by omega] using hH.dim i.castSucc

include v hy

lemma compact_penult (hi : i.val + 1 = n) : CompactSupport (H.step i) :=
  AccessAPI.compact v hy _ (dim_penult hH hi)

variable {A : R.Alg} [IsDomain A] {x : RootPt Y A}
         (hx : point x.pt ⊥ ∈ (H.step i).set)
         (he : point x.pt ⊥ ∉ (H.step (i.val+1)).set)
         (size : i.val + 1 = n ∨ ∃ z : RootPt Y (baseAlg R.k), x = z.map (fromBase A))
include hx he size

lemma spacious (acc : H.Accessible) (hp : H.FinalPure) :
    ∃ t ≤ H.step i, CompactSupport t ∧ point x.pt ⊥ ∈ t.set ∧ Spacious t x := by
  by_cases hi : i.val + 1 = n
  · exact ⟨_,le_rfl,compact_penult v hy hH hi,hx,Or.inl ⟨dim_penult hH hi,hp i hi⟩⟩
  obtain ⟨z,rfl⟩ := size.resolve_left hi
  have eq : point (z.map (fromBase A)).pt ⊥ = point z.pt ⊥ :=
    (point_map _ _ _).trans (congrArg _ (Subsingleton.elim ..))
  rw [eq] at hx he ⊢
  obtain ⟨t,ht,c,y,hy',hx',hd⟩ := acc i (by omega) z hx he
  exact ⟨_,ht,c,closure_minimal (Set.singleton_subset_iff.mpr hy') t.closed hx',
    Or.inr ⟨z,rfl,y,hy',hx',_,by omega,hd⟩⟩

variable [PerfectRing A R.p]

lemma tour [ChartedAPI R.k]
    (acc : H.Accessible) (hp : H.FinalPure) (proper : PQPProper (s.inc ≫ Y.map))
    (vA : VClosed A) {D : Setting R} {r : Reading D O} {d : D.Stone}
    (event : d ∈ x.event r)
    {Z : Space R.k} {j : Y.space ⟶ Z} (rep : PQPRep j)
    {ι : Type*} {U : ι → Space R.k} (f : ∀ k, U k ⟶ Z)
    (cover : ∀ y ∈ (H.step i).set,
      ∃ k, PQPChart (f k) ∧ ptMap j y ∈ Set.range (ptMap (f k))) :
    Nonempty (Tour (H.step i) (H.step (i.val+1)) x r d j f) := by
  obtain ⟨t,ht,c,hz,room⟩ := spacious v hy hH hx he size acc hp
  have ht' : t ≤ s := ht.trans (H.sub i)
  have prop : PQPProper (t.inc ≫ Y.map) :=
    (PQPProper.of_closedImm (t.space_charted hy) (s.space_charted hy)
      (Pixel.closed_narrow hy ht')).comp proper
  let bank W (g : W ⟶ Y.space) := ∃ k, ∃ h : W ⟶ U k, g ≫ j = h ≫ f k
  have hbank (y) (ey : y ∈ t.set) :
      ∃ W g, bank W g ∧ PQPChart g ∧ y ∈ Set.range (ptMap g) := by
    obtain ⟨k,hk,hy'⟩ := cover y (Pixel.le_iff.mp ht ey)
    have q := pb.isPullback j (f k)
    refine ⟨_,_,⟨k,_,q.w⟩,hk.base rep q,?_⟩
    rwa [q.range_ptMap]
  obtain ⟨K,T,b,ne,hb,ev,moving,⟨w,hw,p,a,h,matchSat⟩,W,g,⟨k,e,eq⟩,u,hu⟩ :=
    AccessAPI.access v hy t c prop r d vA x event (all_by_tip t.closed hz) room bank hbank
  have mat : x.act a h = b.main.map (K.regLoc hw ≫ p) := by
    rwa [RootPt.map_comp,b.off]
  refine ⟨K,T,ne,b,Pixel.le_iff.mp ht hb,?_,ev,moving,w,hw,p,a,h,mat,k,e.app u,?_⟩
  · intro hb'
    apply he
    rw [root_act _ x ⊥ a h, mat]
    change point (Y.space.map _ _) _ ∈ _
    rw [point_map]
    exact main_mem b hb' _
  · rw [← hu]
    exact congrArg (·.app u) eq.symm

end Hasse
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

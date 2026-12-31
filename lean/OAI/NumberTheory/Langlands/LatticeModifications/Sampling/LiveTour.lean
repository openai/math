module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BurnTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ThirdAccess

/-! # Tours with dominant place map -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands Langlands
open Langlands.AG Space GD Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
         [AccessAPI R] [ThirdAccessAPI R] [NeZero O.level]

lemma live_tour [ChartedAPI R.k] (v : O.Valid) (hy : Charted Y.space)
    {s t front back : Y.gd.Pixel} (st : t ≤ front) (sf : front ≤ s)
    (high : S.Altitude O.level)
    (proper : PQPProper (s.inc ≫ Y.map))
    (c : CompactSupport t)
    {A : R.Alg} [IsDomain A] [PerfectRing A R.p] (vA : VClosed A)
    {x : RootPt Y A} (hx : point x.pt ⊥ ∈ t.set)
    (he : point x.pt ⊥ ∉ back.set)
    (room : (Spacious t x ∧ Burns back x) ∨ Tracing x)
    {D : Setting R} {r : Reading D O} {d : D.Stone}
    (event : d ∈ x.event r)
    {Z : Space R.k} {j : Y.space ⟶ Z} (rep : PQPRep j)
    {ι : Type*} {U : ι → Space R.k} (f : ∀ k, U k ⟶ Z)
    (cover : ∀ y ∈ front.set,
      ∃ k, PQPChart (f k) ∧ ptMap j y ∈ Set.range (ptMap (f k))) :
    ∃ τ : Tour front back x r d j f, Function.Injective τ.p := by
  have prop : PQPProper (t.inc ≫ Y.map) :=
    (PQPProper.of_closedImm (t.space_charted hy) (s.space_charted hy)

      (Pixel.closed_narrow hy (st.trans sf))).comp proper
  let bank W (g : W ⟶ Y.space) := ∃ k, ∃ h : W ⟶ U k, g ≫ j = h ≫ f k
  have hb (y) (ey : y ∈ t.set) :
      ∃ W g, bank W g ∧ PQPChart g ∧ y ∈ Set.range (ptMap g) := by
    obtain ⟨k,hk,hy'⟩ := cover y (Pixel.le_iff.mp st ey)
    have q := pb.isPullback j (f k)
    refine ⟨_,_,⟨k,_,q.w⟩,hk.base rep q,?_⟩
    rwa [q.range_ptMap]
  have access := fun trace =>
    ThirdAccessAPI.access v hy t c high prop r d vA x event (all_by_tip t.closed hx) trace bank hb
  -- Obtain third access conclusion whether or not tracing
  have ex : ∃ (K : CFF.FunctionField R.k) (T : Finset K.Places) (b : BG Y K T),
      T.Nonempty ∧ point b.gen.pt ⊥ ∈ t.set ∧ d ∈ b.event r ∧ Moving b ∧
      (∃ w, w ∉ T ∧ ∃ (p : K.Loc w ⟶ A), Function.Injective p ∧
         ∃ a h, x.act a h = (b.sat w).map p) ∧
      (∃ W g, bank W g ∧ b.main.pt ∈ Set.range g.app) := by
    rcases room with ⟨sp,burn⟩|trace
    · obtain ⟨K,T,b,n,i,e,m,⟨w,h,p,a,k,r⟩,l⟩ :=
        AccessAPI.access v hy t c prop r d vA x event (all_by_tip t.closed hx) sp bank hb

      exact ⟨K,T,b,n,i,e,m,⟨w,h,p,burn.injective p r,a,k,r⟩,l⟩
    exact access trace
  obtain ⟨K,T,b,n,i,e,m,⟨w,h,p,inj,a,k,xm⟩,W,g,⟨l,q,z⟩,y,u⟩ := ex
  have eq : x.act a k = b.main.map (K.regLoc h ≫ p) := by rw [RootPt.map_comp,b.off,xm]
  refine ⟨⟨K,T,n,b,Pixel.le_iff.mp st i,?_,e,m,w,h,p,a,k,eq,l,q.app y,?_⟩,inj⟩
  · intro hb'
    apply he
    rw [root_act _ x ⊥ a k, eq]
    change point (Y.space.map _ _) _ ∈ _
    rw [point_map]
    exact main_mem b hb' _
  rw [← u]; exact congrArg (·.app y) z.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

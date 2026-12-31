module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.World

/-!
# Pair sites on a sampler world
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

def stage (e : Season f F) : World e.C S.Rung e.Pair where
  strings z := mate z false
  has x v z := ∃ a : Cradle e, x = a.x ∧ v = a.vec ∧ z = a.site
  near s := e.C.duo.Near (.const s)
  allows g := ∃ a : e.C.duo.FlatArc _, ∀ p, g p = a.strings p

lemma Cradle.has (a : Cradle e) : (stage e).has a.x a.vec a.site :=
  ⟨a,rfl,rfl,rfl⟩

lemma stage_has (h : e.Active T N) (hc : BoxReady e.C) (x : e.C.Framed)
    {z} (hz : z ∈ e.here) (hx : x.strings = mate z false) :
    ∃ v, (stage e).has x v z := by
  obtain ⟨q,s⟩ := exists_sat h hc x (y:=mate z true) (by rw [hx]; exact hz)
  exact ⟨_,⟨x,q⟩,rfl,rfl,((congr (congrArg twice hx) s).trans (twice_mate z)).symm⟩

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- Family of realizations on an affinoid. -/
structure Float (c : (A →ₐ[F.K] F.K) → Cradle e) : Prop where
  front : ∃ a : e.C.FlatArc A, ∀ p, (c p).x = a.eval p
  back : ∃ a : e.C.FlatArc A, ∀ p, (c p).second = a.eval p

lemma Float.allows {c : (A →ₐ[F.K] F.K) → Cradle e} (h : Float c) :
    (stage e).allows (fun p => (c p).site) := by
  obtain ⟨x,hx⟩ := h.front
  obtain ⟨y,hy⟩ := h.back
  obtain ⟨z,hz⟩ := flat_twice x y
  exact ⟨z,fun p => by change (c p).site = _; rw [Cradle.site,hx,hy,hz]; rfl⟩

lemma flat_sat_const (h : e.Active T N) (a : e.C.FlatArc A) (q : Cable S F) :
    ∃ y : e.C.FlatArc A, ∀ p, sat e (a.eval p) q = y.eval p := by
  obtain ⟨y,hy⟩ := flat_sat h a ((F.perf A).incl.w ∘ q)
  exact ⟨y,fun p => by rw [hy]; exact congrArg (sat e _) (funext fun r => (w_pull _ _).symm)⟩

lemma Float.twist {c : (A →ₐ[F.K] F.K) → Cradle e} (g : Float c)
    (h : e.Active T N) (j : Twist S F) :
    Float (fun p => j.go (c p)) := by
  obtain ⟨x,hx⟩ := g.front
  obtain ⟨y,hy⟩ := g.back
  obtain ⟨x',hx'⟩ := flat_sat_const h x j.front
  obtain ⟨y',hy'⟩ := flat_sat_const h y j.back
  exact ⟨⟨x',fun p => by rw [← hx',← hx]; rfl⟩,
    ⟨y',fun p => by rw [Twist.second _ _ h,hy,hy']⟩⟩

def fanout (e : Season f F) (x : e.C.Framed) (v : F.Vec S.Rung) : Cradle e :=
  ⟨x,WittVector.teichmuller R.p ∘ v⟩

lemma fanout_vec (x : e.C.Framed) (v : F.Vec S.Rung) :
    (fanout e x v).vec = v := by
  funext r
  change WittVector.constantCoeff (WittVector.teichmuller R.p (v r)) = _
  simp

lemma fanout_second (x : e.C.Framed) (v : F.Vec S.Rung) :
    (fanout e x v).second = x.button (tick e * v) :=
  congrArg (ply x) (show scale e (WittVector.teichmuller R.p ∘ v) =
    WittVector.teichmuller R.p ∘ (tick e * v) from funext fun _ => (map_mul ..).symm)

lemma float_fanout (h : e.Active T N) (a : e.C.FlatArc A) (v : F.FlatVec S.Rung A) :
    Float (fun p => fanout e (a.eval p) (v.atPt p)) := by
  obtain ⟨y,hy⟩ := flat_sat h a (WittVector.teichmuller R.p ∘ v)
  refine ⟨⟨a,fun _ => rfl⟩,⟨y,fun p => ?_⟩⟩
  rw [hy]
  exact congrArg (sat e (a.eval p)) (funext fun r => (w_teich (F.eval p) (v r)).symm)

lemma fanout_through (h : e.Active T N) (a : e.C.FlatArc A)
    (v : F.FlatVec S.Rung A) (p) (q : Cable S F) (hq : v.atPt p = zeroeth q) :
    ∃ c : _ → Cradle e, Float c ∧ c p = ⟨a.eval p,q⟩ ∧
      ∀ z, a.eval z = (c z).x ∧ v.atPt z = (c z).vec := by
  let l (r) := q r - WittVector.teichmuller R.p (v.atPt p r)
  let w z (r) := l r + WittVector.teichmuller R.p (v.atPt z r)
  obtain ⟨y,hy⟩ := flat_sat h a (fun r =>
    (F.perf A).incl.w (l r) + WittVector.teichmuller R.p (show (F.perf A).ball from v r))
  refine ⟨fun z => ⟨a.eval z,w z⟩,⟨⟨a,fun _ => rfl⟩,⟨y,fun z => ?_⟩⟩,?_,fun z => ⟨rfl,?_⟩⟩
  · rw [hy]
    apply congrArg (sat e (a.eval z))
    funext r
    rw [Function.comp_apply,map_add,w_pull,w_teich]
    rfl
  · exact congrArg (Cradle.mk _) (funext fun r => sub_add_cancel ..)
  · funext r
    change _ = WittVector.constantCoeff (w z r)
    dsimp only [w,l]; rw [map_add,map_sub]; simp [hq,zeroeth]

lemma stage_valid (h : e.Active T N) (hc : BoxReady e.C) : (stage e).Valid where
  equiv _ := ⟨fun _ => Near.refl _ _,Near.symm,Near.trans⟩
  mono p d := Near.mono p (Depths.const_mono d)
  smul n j := Near.smul n (R.duoDiagonal j)
  has_smul := by
    rintro _ _ _ ⟨a,rfl,rfl,rfl⟩ j
    rw [← a.smul_site h]
    exact Cradle.has (j • a)
  eq := by rintro _ _ _ ⟨a,rfl,rfl,rfl⟩; rfl
  reframe := by
    rintro _ _ _ ⟨a,rfl,rfl,rfl⟩ x hx
    exact stage_has h hc x (a.here h) hx
  through := by
    rintro _ _ _ _ _ _ _ a v _ p _ ⟨⟨x,q⟩,hx,hq,rfl⟩
    change _ = x at hx
    subst x
    obtain ⟨c,g,ep,t⟩ := fanout_through h a v p q hq
    exact ⟨_,g.allows,congrArg Cradle.site ep,fun z => ⟨c z,(t z).1,(t z).2,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

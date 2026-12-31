module

public import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint
public import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
public import OAI.NumberTheory.Langlands.HasRank.Away

/-! # Chains on perfect tests -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space LatGlue

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B C : CommAlgCat.{0} k}


namespace Lat
variable [PerfectRing A p] {L M : Lat p n A} {r : ℕ}

lemma down_away (h : ∀ q : PrimeSpectrum A, ∃ s ∉ q.asIdeal,
    Down r (L.map (toAway s).hom.toRingHom) (M.map (toAway s).hom.toRingHom)) :
    Down r L M := by
  obtain ⟨_,_,s,hs,h⟩ := finite_cover h
  have le := le_cover hs M L (fun i ↦ (h i).le)
  refine ⟨le, fun x hx ↦ mem_cover hs M _ (fun i ↦ ?_), ?_⟩
  · rw [map_smulₛₗ, map_natCast]
    exact (h i).smul_mem (L.baseMap _ ⟨x,hx⟩).property
  · apply HasRank.of_principal_locus
    intro q
    obtain ⟨i,hi⟩ := hs q
    exact ⟨_,hi, (h i).hasRank.to_principal_locus (s i)
      ((Move.base p n (toAway (s i)).hom.toRingHom).isBC_quotMap le rfl rfl)⟩

lemma pt_down : lat.Down r L.pt M.pt ↔ Down r L M := by
  refine ⟨fun h ↦ down_away fun q ↦ ?_, fun h ↦ h.pt⟩
  obtain ⟨s,hs,B,_,f,⟨_,_⟩,e,L',M',h,rfl,rfl⟩ := (h q).exists_away
  change ((lat p k n).map f L'.pt,(lat p k n).map f M'.pt) =
    ((lat p k n).map _ L.pt,(lat p k n).map _ M.pt) at e
  rw [← pt_map, ← pt_map, ← pt_map, ← pt_map] at e
  obtain ⟨e,e'⟩ := Prod.mk.inj e
  refine ⟨_, hs, ?_⟩
  rw [← pt_injective e, ← pt_injective e']
  exact h.map _

end Lat

lemma Lats.pt_edge [PerfectRing A p] {s : Step n E} {x y : Lats p n E A} :
    latSpace.Edge s x.pt y.pt ↔ Lats.Edge s x y := by
  refine ⟨fun h ↦ ⟨?_, fun i hi ↦ Lat.pt_injective (h.inactive i hi)⟩, fun h ↦ h.pt⟩
  cases hs : s.down
  · exact Lat.pt_down.mp (h.up hs)
  · exact Lat.pt_down.mp (h.down hs)

variable {w : List (Step n E)}

lemma Chain.pt_bijective [PerfectRing A p] :
    Function.Bijective (pt : Chain p w A → chain p k w A) := by
  constructor
  · intro x y e
    exact Path.ext fun i ↦ Lats.pt_bijective.injective (congrArg (·.v i) e)
  · intro x
    choose v hv using fun i ↦ Lats.pt_bijective.surjective (x.v i)
    refine ⟨⟨_,v w.length,v,rfl,?_,?_⟩, chain.ext hv⟩
    · intro i hi
      apply Lats.pt_bijective.injective
      rw [hv, hv, x.v_last i hi, x.v_length]
    · intro i hi
      rw [← Lats.pt_edge, hv, hv]
      exact x.edge i hi

lemma latSpace.edge_local {s : Step n E} {x y : latSpace p k n E A}
    (h : ZLocal A fun f ↦ Edge s ((latSpace p k n E).map f x) ((latSpace p k n E).map f y)) :
    Edge s x y := by
  refine ⟨?_, fun i hi ↦ LocEq.eq (h.mono fun _ h ↦ h.inactive i hi)⟩
  cases hs : s.down
  · exact lat.down_local (h.mono fun _ h ↦ h.up hs)
  · exact lat.down_local (h.mono fun _ h ↦ h.down hs)

instance : ZariskiSep (chain p k w) :=
  ⟨fun h ↦ chain.ext fun i ↦ LocEq.eq (h.mono fun _ e ↦ congrArg (·.v i) e)⟩

set_option backward.isDefEq.respectTransparency.types false in
instance : Zariski (chain p k w) := by
  apply Zariski.mk'
  intro A S hs f
  choose v hv using fun i ↦ Zariski.exists_glue S hs (f ≫ chain.vertex p k w i)
  simp only [Space.comp_app, chain.vertex_app] at hv
  refine ⟨⟨_, v w.length, v, rfl, ?_, ?_⟩, fun _ φ h ↦ chain.ext (fun i ↦ hv i φ h)⟩
  · intro i hi
    exact LocEq.eq (hs.mono fun φ h ↦ by rw [hv i φ h,hv _ φ h,
      Path.v_last _ i hi, Path.v_length])
  · intro i hi
    apply latSpace.edge_local
    exact hs.mono fun φ h ↦ by rw [hv i φ h,hv _ φ h]; exact Path.edge ..

lemma perfectGen_back {X : Space k} [PerfectLocal p X]
    (P : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p], X B → Prop)
    (x : X (core p A)) (h : (perfectGen p P).mem (X.map (core.proj p A) x)) :
    ZLocal A fun φ ↦ (perfectGen p P).mem (X.map (core.map p φ) x) := by
  apply h.bind
  rintro B φ ⟨D,_,f,y,e,hy⟩
  have e' : X.map (core.proj p B) (X.map (core.lift p f) y) =
      X.map (core.proj p B) (X.map (core.map p φ) x) := by
    rw [← X.map_comp, ← X.map_comp, core.lift_proj, core.map_proj, X.map_comp]; exact e
  refine (PerfectLocal.back_eq p e').mono fun ψ eq ↦ ?_
  rw [core.map_comp, X.map_comp, ← eq, ← X.map_comp]
  exact (perfectGen p P).map _ (perfectGen_mem _ _ hy)

lemma lat.back_down {x y : lat p k n (core p A)} {r}
    (h : Down r ((lat p k n).map (core.proj p A) x) ((lat p k n).map (core.proj p A) y)) :
    ZLocal A fun φ ↦ Down r ((lat p k n).map (core.map p φ) x)
      ((lat p k n).map (core.map p φ) y) :=
  perfectGen_back (X := lat p k n ×ₛ lat p k n) _ (x,y) h

variable [Finite E]

lemma latSpace.back_edge {x y : latSpace p k n E (core p A)} {s : Step n E}
    (h : Edge s ((latSpace p k n E).map (core.proj p A) x)
      ((latSpace p k n E).map (core.proj p A) y)) :
    ZLocal A fun φ ↦ Edge s ((latSpace p k n E).map (core.map p φ) x)
      ((latSpace p k n E).map (core.map p φ) y) := by
  have hi := ZLocal.all fun i : {i // i ≠ s.factor} ↦
    PerfectLocal.back_eq (X := lat p k n) p (h.inactive i.1 i.2)
  cases hs : s.down
  · exact ((lat.back_down (h.up hs)).and hi).mono fun _ h ↦
      ⟨by rw [hs]; exact h.1, fun i e ↦ h.2 ⟨_,e⟩⟩
  · exact ((lat.back_down (h.down hs)).and hi).mono fun _ h ↦
      ⟨by rw [hs]; exact h.1, fun i e ↦ h.2 ⟨_,e⟩⟩

instance : PerfectLocal p (chain p k w) := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro A x y e
    erw [coreProj_app, coreProj_app] at e
    have hi := ZLocal.all fun i : Fin (w.length+1) ↦
      PerfectLocal.back_eq (X := latSpace p k n E) p
        (x := x.v i) (y := y.v i) (congrArg (·.v i.val) e)
    exact hi.mono fun _ h ↦ Path.ext_of_le fun j hj ↦ h ⟨j, by omega⟩
  · intro A x
    apply ZLocal.bind (ZLocal.all fun i : Fin (w.length+1) ↦
      (PerfectLocal.zarEquiv (p := p) (X := latSpace p k n E)).surj (x.v i))
    intro B φ h
    choose u hu using h
    let Y := latSpace p k n E
    let v (i : ℕ) : Y (core p B) := u ⟨min i w.length, by omega⟩
    have hv (i) : Y.map (core.proj p B) (v i) = Y.map φ (x.v i) := by
      unfold v
      refine (hu _).trans ?_
      change Y.map _ (x.v (min i w.length)) = _
      rcases le_total i w.length with hi | hi
      · rw [min_eq_left hi]
      · rw [min_eq_right hi,x.v_last i hi,x.v_length]
    have he := ZLocal.all fun i : Fin w.length ↦
      latSpace.back_edge (s := w[i]) (x := v i) (y := v (i.val + 1)) (by
        rw [hv,hv]
        exact latSpace.mapEdge _ (x.edge _ i.isLt))
    refine he.mono fun {C} ψ h ↦ ?_
    let v' (i : ℕ) := Y.map (core.map p ψ) (v i)
    refine ⟨⟨_,v' w.length,v',rfl,?_,fun i hi ↦ h ⟨i,hi⟩⟩, chain.ext fun i ↦ ?_⟩
    · intro i hi
      simp [v',v,min_eq_right hi]
    · change Y.map (core.proj p C) (Y.map _ (v i)) = Y.map (φ ≫ ψ) (x.v i)
      rw [← Y.map_comp, core.map_proj, Y.map_comp, hv, Y.map_comp]

instance : IsPerfect p (chain p k w) := PerfectLocal.isPerfect p

end OAI.NumberTheory.Langlands.LatticeModifications

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Request

/-! # Patching on a polarized base -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}
open Dormant Site
variable {X : Space R.k}
  {m : Prop} {z : i.Q.Pixel} {L : ELine i.Q.gd}

lemma focus_closed [C.Flourishes] [ChartedAPI R.k] [GD.FloorAPI R.k]
    {f : z.space ⟶ X} (g : GD.Map z.gd (GD.discrete X) f)
    {d} (c : IsClosed d) :
    ∃ t ≤ z, ptMap f ⁻¹' d = ptMap z.inc ⁻¹' t.set := by
  have h := C.battalion.floor i
  obtain ⟨I,a,b,e⟩ := (h.pixel z).trim (c.preimage (continuous_ptMap f))
    (GD.Stable.preimage (fun _ => Iff.rfl) g)
  obtain ⟨J,st,_,m,rfl⟩ := h.lift z I a b
  exact ⟨⟨_,J.isClosed_vanishing,st.stable⟩,m,e.symm.trans (J.vanishing_pull _)⟩

variable [Finite σ] [C.Wealthy] [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [EngineAPI.{max 1 u} R.k]
  [ChartedAPI R.k] [GD.FloorAPI R.k] [StampAPI] [AmpleAPI] [MistSprayAPI R.k]

lemma dome (p : PerfectQP X) {M : ELine (GD.discrete X)} (a : Ample M.val)
    (s : Seed m i L) (h : z ≤ i.cap)
    {f : z.space ⟶ X} (g : GD.Map z.gd (GD.discrete X) f)
    (e : (L.pull z.map).sheaf ≅ (M.pull g).sheaf)
    (x : (i.spot z).K) (y : pile X)
    (v : WK.pullG g (fun _ _ => h (z.mem _)) y = x)
    (ih : ∀ d, IsClosed d → d ≠ Set.univ →
      ∀ t (k : t ≤ z), (∀ q, ptMap ((zoom k).f ≫ f) q ∈ d) → Ask m _ (zoomK k x)) :
    Ask m z x := by
  have step (d) (c : IsClosed d) (n : d ≠ Set.univ) :
      ∃ t, ∃ k : t ≤ z, ptMap f ⁻¹' d = ptMap z.inc ⁻¹' t.set ∧ Ask m _ (zoomK k x) := by
    obtain ⟨t,k,r⟩ := focus_closed g c
    refine ⟨t,k,r,ih d c n t k fun q => ?_⟩
    rw [ptMap_comp,← Set.mem_preimage,r,Set.mem_preimage,← ptMap_comp]
    exact t.mem _
  by_contra bad
  have : Nonempty X.Pt := by
    by_contra! q
    apply bad; apply Ask.void
    exact Set.eq_empty_iff_forall_notMem.mpr (fun t h =>
      let ⟨y,_⟩ := z.range.symm.subset h
      isEmptyElim (ptMap f y))
  have : IrreducibleSpace X.Pt := by
    refine { isPreirreducible_univ := isPreirreducible_iff_isClosed_union_isClosed.mpr ?_,
             toNonempty := inferInstance }
    intro d d' c c' l
    by_contra! u
    obtain ⟨t,k,r,w⟩ := step _ c (fun h => u.1 h.ge)
    obtain ⟨t',k',r',w'⟩ := step _ c' (fun h => u.2 h.ge)
    refine bad (Ask.cover ⟨k,k',?_⟩ w w')
    intro y hy
    obtain ⟨q,rfl⟩ := z.range.symm.subset hy
    exact (l (Set.mem_univ (ptMap f q))).imp
      (fun p => r.subset p) (fun p => r'.subset p)
  obtain ⟨d,c,n,r⟩ := radiates.{max 1 u} p a y
  obtain ⟨t,k,l,w⟩ := step _ c n
  let P : Plot i := ⟨m,z,t,k.trans h⟩
  have hit : P.Hit x := by
    subst x
    exact Plot.ray_hit (w:=P) h s r g e l.subset
  exact bad (Ask.patch (w:=P) k hit w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

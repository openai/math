module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Replica

/-!
# Passage via an arrow in the path atlas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open Set _root_.CategoryTheory AG Space Mint SlotLevel

private lemma same_start {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
    {a b c} {I : GD.Map G H a} {J : GD.Map G H b} {K : GD.Map G H c}
    (e : I.arr = J.arr) (α : GD.Transform J K) :
    ∃ β : GD.Transform I K, β.obj = α.obj := by
  obtain rfl := GD.sameObj e
  cases I; cases J; cases e
  exact ⟨α,rfl⟩

private lemma same_cap {k : Type} [Field k] {X Y : Node k} {u : Y.Map X}
    {v} {V : GD.Map Y.gd X.gd v} (β : GD.Transform u.map V) :
    ptMap v ⁻¹' X.cap ⊆ Y.cap := by
  have a : β.obj ≫ X.gd.src = u.f := hom_ext fun _ y => (β.edge y).src
  have b : β.obj ≫ X.gd.tgt = v := hom_ext fun _ y => (β.edge y).tgt
  intro y h
  apply u.sub
  rw [← b,Set.mem_preimage,ptMap_comp] at h
  rw [← a,Set.mem_preimage,ptMap_comp]
  exact (X.stable _).mpr h

variable {R : Roster} [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {S : Shape R} {a : ℕ} {q : Eon}
  {h : q.Valid S a} {i : R.I} {w t l s} (r : h.Stamp i w t l s)
  {Y : Node R.k}

lemma Stamp.tip {f} {F : GD.Map Y.gd (S.gd q.l) f}
    {a₀} {D : GD.Map Y.gd (r.level.world R.p R.k R.σ) a₀}
    (α : GD.Transform D (F.trans r.route))
    {u : Y.Map (r.level.plate R.p R.k R.σ)}
    (e : u.map.arr ≫ r.tray.map.arr = D.arr) :
    ∃ v : Y.Map (h.node i Unit),
      (h.grounded i v).arr = F.arr ∧
      u.Agrees (v.trans r.facet) ∧
      ∀ {A : R.Alg} (z : Y.space A), ∃ hz, (v.trans r.facet).f.app z =
        r.tray.act (α.obj.app z) (u.f.app z) hz := by
  obtain ⟨a,e'⟩ := same_start (I := u.map.trans r.tray.map) e α
  obtain ⟨w,W,β,-,arr,obj⟩ := r.tray.cart.transport a
  let u' : Y.Map (r.level.plate R.p R.k R.σ) := ⟨w,W,same_cap β⟩
  obtain ⟨v,va,ve⟩ := r.lift (u := u') (V := F) arr
  refine ⟨v,va,?_⟩
  rw [ve]
  refine ⟨⟨β⟩,fun z => ?_⟩
  rw [← e', ← obj]
  have s := (β.edge z).src
  have t := (β.edge z).tgt
  rw [← s]
  exact ⟨_,t.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

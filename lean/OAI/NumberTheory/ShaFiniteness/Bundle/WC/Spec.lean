module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Grade
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Graph

/-! Consequences of the specialization laws. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


@[simp] theorem rank_loc (v) : (A.loc v).rank = A.obj.vol := by
  simpa using A.rank_red v ⊤

theorem len_trace (v) {d} (hd : 0 ≤ d) (X) :
    len (A.trace v d X) = len X * d := by
  rw [Contour.trace, Tower.Sub.len_cut_down _ _ hd, W.unit, one_mul, rank_red]

omit [W.Sound] in
theorem trace_mono (v d) : Monotone (A.trace v d) :=
  fun _ _ h => Tower.Sub.cut_mono (A.red_mono v h) _ _

@[simp] theorem trace_top (v d) : A.trace v d ⊤ = ⊤ := by simp [Contour.trace]
@[simp] theorem trace_bot (v d) : A.trace v d ⊥ = ⊥ := by simp [Contour.trace]

variable {A B} {C D : W.Bundle} {f f' : A.obj ⟶ₒ B.obj} {v : V}
  {g g' : A.loc v ⟶ₜ B.loc v}

omit [W.Sound] in
theorem sync_iff : A.Sync B f v g ↔ (A.prod B).red v f.graph = g.graph := by
  rw [Tower.Sub.ext_iff]
  simp -index only [Tower.Hom.mem_graph]
  exact ⟨fun h z => h _ _,fun h x y => h (x,y)⟩

omit [W.Sound] in
theorem Sync.graph (h : A.Sync B f v g) : (A.prod B).red v f.graph = g.graph :=
  sync_iff.mp h

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom.graphOn_top {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y) :
    f.graphOn ⊤ = f.graph := by simp [Obj.Hom.graphOn]

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom.len_graph {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y) :
    len f.graph = X.vol := by rw [← f.graphOn_top, Obj.Hom.len_graphOn, len_top]


theorem sync_of_le (h : (A.prod B).red v f.graph ≤ g.graph) :
    A.Sync B f v g :=
  sync_iff.mpr (Tower.Sub.eq_of_rank h (by rw [rank_red, Obj.Hom.len_graph]; simp))

theorem sync_of_ge (h : g.graph ≤ (A.prod B).red v f.graph) :
    A.Sync B f v g :=
  sync_iff.mpr (Tower.Sub.eq_of_rank h (by rw [rank_red, Obj.Hom.len_graph]; simp)).symm

theorem Sync.prod {f' : A.obj ⟶ₒ C.obj} {g' : A.loc v ⟶ₜ C.loc v}
    (h : A.Sync B f v g) (k : A.Sync C f' v g') :
    A.Sync (B.prod C) (f.prod f') v (g.prod g') := by
  convert ((B.spec_inl C v).sync.comp h).add ((B.spec_inr C v).sync.comp k) using 1
  · exact Obj.Hom.ext fun _ => (Prod.ext (add_zero _) (zero_add _)).symm
  · exact Tower.Hom.ext fun _ => (Prod.ext (add_zero _) (zero_add _)).symm

theorem Sync.prodMap {f' : C.obj ⟶ₒ D.obj} {g' : C.loc v ⟶ₜ D.loc v}
    (h : A.Sync B f v g) (k : C.Sync D f' v g') :
    (A.prod C).Sync (B.prod D) (f.prodMap f') v (g.prodMap g') :=
  (h.comp (A.spec_fst C v).sync).prod (k.comp (A.spec_snd C v).sync)


/-- Reflect along a specializing monomorphism. -/
theorem Sync.of_comp_injective {f' : B.obj ⟶ₒ C.obj} {g' : B.loc v ⟶ₜ C.loc v}
    (h : B.Sync C f' v g') (hi : Function.Injective g')
    (k : A.Sync C (f'.comp f) v (g'.comp g)) : A.Sync B f v g := by
  apply sync_of_le
  rintro ⟨x,y⟩ hx
  rw [Tower.Hom.mem_graph]
  exact hi ((k _ _).mp (((A.spec_id v).sync.prodMap h).carries
    (Obj.Hom.map_le.mpr fun _ hz => congrArg f' (Obj.Hom.mem_graph.mp hz)) hx))

theorem Sync.of_comp_surjective {f' : C.obj ⟶ₒ A.obj} {g' : C.loc v ⟶ₜ A.loc v}
    (h : C.Sync A f' v g') (hs : Function.Surjective g')
    (k : C.Sync B (f.comp f') v (g.comp g')) : A.Sync B f v g := by
  apply sync_of_ge
  rintro ⟨x,y⟩ hx
  obtain ⟨x,rfl⟩ := hs x
  have hx' := (k x y).mpr ((Tower.Hom.mem_graph g).mp hx)
  exact (h.prodMap (B.spec_id v).sync).carries
    (Obj.Hom.map_le.mpr fun _ hz => hz) hx'


theorem Sync.inverse {f' : B.obj ⟶ₒ A.obj} {g' : B.loc v ⟶ₜ A.loc v}
    (h : A.Sync B f v g)
    (l : Function.LeftInverse f' f)
    (l' : Function.LeftInverse g' g)
    (r' : Function.RightInverse g' g) :
    B.Sync A f' v g' := by
  apply h.of_comp_surjective r'.surjective
  rw [show f'.comp f = A.obj.id from Obj.Hom.ext l,
    show g'.comp g = (A.loc v).id from Tower.Hom.ext l']
  exact (A.spec_id v).sync

theorem Sync.leftInverse {f' : B.obj ⟶ₒ A.obj} {g' : B.loc v ⟶ₜ A.loc v}
    (h : A.Sync B f v g) (k : B.Sync A f' v g') (l : Function.LeftInverse f' f) :
    Function.LeftInverse g' g := by
  have h' := k.comp h
  rw [show f'.comp f = A.obj.id from Obj.Hom.ext l] at h'
  exact DFunLike.congr_fun (h'.unique (A.spec_id v).sync)


namespace Spec

theorem carries (h : A.Spec B f v g) {X Y} (k : f.map X ≤ Y) :
    g.Carries (A.red v X) (B.red v Y) := h.sync.carries k

theorem bar_map_le (h : A.Spec B f v g) (d) {X Y} (k : f.map X ≤ Y) :
    (h.bar d).map (A.trace v d X) ≤ B.trace v d Y := by
  rw [Obj.Hom.map_le]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
  rw [bar,Tower.Hom.win_cls]
  exact Tower.Sub.mem_cut.mpr ⟨_,h.carries k hx,rfl⟩

theorem comp {f' : B.obj ⟶ₒ C.obj} {g' : B.loc v ⟶ₜ C.loc v}
    (h : B.Spec C f' v g') (k : A.Spec B f v g) : A.Spec C (f'.comp f) v (g'.comp g) :=
  ⟨h.sync.comp k.sync,h.sends.comp k.sends⟩

theorem add (h : A.Spec B f v g) (k : A.Spec B f' v g') : A.Spec B (f+f') v (g+g') :=
  ⟨h.sync.add k.sync,h.sends.add k.sends⟩

theorem neg (h : A.Spec B f v g) : A.Spec B (-f) v (-g) :=
  ⟨h.sync.neg,h.sends.neg⟩

theorem sub (h : A.Spec B f v g) (k : A.Spec B f' v g') : A.Spec B (f-f') v (g-g') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg


theorem prod {f' : A.obj ⟶ₒ C.obj} {g' : A.loc v ⟶ₜ C.loc v}
    (h : A.Spec B f v g) (k : A.Spec C f' v g') :
    A.Spec (B.prod C) (f.prod f') v (g.prod g') :=
  ⟨h.sync.prod k.sync, fun _ hx => ⟨h.sends hx,k.sends hx⟩⟩

theorem prodMap {f' : C.obj ⟶ₒ D.obj} {g' : C.loc v ⟶ₜ D.loc v}
    (h : A.Spec B f v g) (k : C.Spec D f' v g') :
    (A.prod C).Spec (B.prod D) (f.prodMap f') v (g.prodMap g') :=
  ⟨h.sync.prodMap k.sync, fun _ hx => ⟨h.sends hx.1,k.sends hx.2⟩⟩

end OAI.NumberTheory.ShaFiniteness.WC.Bundle.Spec

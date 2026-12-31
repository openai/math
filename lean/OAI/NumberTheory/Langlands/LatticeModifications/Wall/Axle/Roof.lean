module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Whisk
public import OAI.NumberTheory.Langlands.MeadowOpen
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Roof: Charted normal spaces pure of common generic dimension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open Langlands

set_option autoImplicit false

open Langlands.AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {k : Type} [Field k] {X Y Z U V : Space k} {d : ℕ∞}

structure Roof (X : Space k) (d : ℕ∞) : Prop where
  chart : Charted X
  normal : NormalP X
  top (x : X.Pt) : IsMin x → dimCl x = d

section
variable [ChartDimAPI k]

lemma Roof.etale (r : Roof Y d) (hx : Charted X) {f : X ⟶ Y} (hf : Etale f) :
    Roof X d where
  chart := hx
  normal := r.normal.etale hf
  top x h := by
    rw [← hx.dimCl_etale r.chart hf x]
    exact r.top _ ((hx.min_etale r.chart hf _).mpr h)

lemma Roof.openImm (r : Roof Y d) {f : X ⟶ Y} (hf : OpenImm f) : Roof X d :=
  r.etale (r.chart.openImm hf) hf.etale

lemma Roof.desc (r : Roof X d) (hy : Charted Y) {f : X ⟶ Y}
    (hf : Etale f) (surj : Function.Surjective (ptMap f)) : Roof Y d where
  chart := hy
  normal := NormalP.local_of fun y => ⟨_,_,hf,surj y,r.normal⟩
  top y h := by
    obtain ⟨x,rfl⟩ := surj y
    rw [r.chart.dimCl_etale hy hf]
    exact r.top _ ((r.chart.min_etale hy hf _).mp h)

lemma Roof.pb (r : Roof Y d) (hx : Charted X) (hz : Charted Z)
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : ∀ {V : Space k} {u : V ⟶ X}, PQPChart u → Etale (u ≫ f)) :
    Roof (pb f g) d := by
  obtain ⟨V,u,hu,surj⟩ := hx.atlas
  have sq := pb.isPullback u (pb.fst f g)
  have sq' := sq.paste_vert (pb.isPullback f g)
  have ct := hx.pb r.chart hz f g
  apply (r.etale (hu.charted.pb ct hx _ _) (ChartedAPI.etale_base (hf hu) sq')).desc ct
    (ChartedAPI.etale_base hu.etale sq)
  intro x
  obtain ⟨y,e⟩ := surj (ptMap (pb.fst f g) x)
  obtain ⟨_,_,hx⟩ := sq.exists_pt y x e
  exact ⟨_,hx⟩

lemma Roof.wide (r : Roof X d) (s : Roof Y d) (x : X.Pt) :
    ∃ z ≤ x, ∀ y : Y.Pt, dimCl y ≤ dimCl z := by
  have := r.chart.quasiSober
  have := s.chart.quasiSober
  obtain ⟨z,hz,le⟩ := pt_exists_isMin x
  refine ⟨z,le,fun y => ?_⟩
  obtain ⟨w,hw,le⟩ := pt_exists_isMin y
  rw [r.top _ hz,← s.top _ hw]
  exact dimCl_le le

end

lemma open_prod {f : X ⟶ Y} {g : U ⟶ V} (hf : OpenImm f) (hg : OpenImm g) :
    OpenImm (prod.map f g) := by
  have h : IsPullback (prod.fst ..) (prod.map f (𝟙 U)) f (prod.fst ..) :=
    .of_bot (prod.isPullback X U) rfl (prod.isPullback Y U)
  have h' : IsPullback (prod.snd ..) (prod.map (𝟙 Y) g) g (prod.snd ..) :=
    .of_bot (prod.isPullback Y U).flip rfl (prod.isPullback Y V).flip
  exact (hf.base h).comp (hg.base h')

lemma existence_roof [ChartDimAPI k] (cx : Charted X) (nx : NormalP X)
    (ix : IsIrreducible (Set.univ : Set X.Pt)) : ∃ d, Roof X d := by
  have := cx.quasiSober
  obtain ⟨x,hx⟩ := QuasiSober.sober ix isClosed_univ
  refine ⟨dimCl x,cx,nx,fun y hy => ?_⟩
  have le : x ≤ y := pt_le_iff.mpr (by rw [hx.def]; trivial)
  exact le_antisymm (dimCl_le le) (dimCl_le (hy le))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

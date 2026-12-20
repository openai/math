module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Anchor
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat

/-!
# Wire operations
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] (A B : W.Bundle)


theorem id : R.Wire A A A.obj.id (fun v => (A.loc v).id) :=
  ⟨Kit.Law.id _,fun _ => .id⟩

theorem zero : R.Wire A B 0 0 :=
  ⟨Kit.Law.zero _ _, fun _ => .zero⟩

namespace Wire
variable {R A B} {C : W.Bundle}
variable {f f' : A.obj ⟶ₒ B.obj} {g g' : ∀ v, A.loc v ⟶ₜ B.loc v}

theorem comp (h : R.Wire A B f g)
    {f' : C.obj ⟶ₒ A.obj} {g' : ∀ v, C.loc v ⟶ₜ A.loc v}
    (h' : R.Wire C A f' g') :
    R.Wire C B (f.comp f') (fun v => (g v).comp (g' v)) :=
  ⟨h.arrow.comp h'.arrow, fun v => (h.sends v).comp (h'.sends v)⟩

theorem add (h : R.Wire A B f g) (h' : R.Wire A B f' g') :
    R.Wire A B (f + f') (g + g') :=
  ⟨h.arrow.add h'.arrow, fun v => (h.sends v).add (h'.sends v)⟩

theorem neg (h : R.Wire A B f g) : R.Wire A B (-f) (-g) :=
  ⟨h.arrow.neg, fun v => (h.sends v).neg⟩

theorem carries (h : R.Wire A B f g) (v) {X Y} (hl : f.map X ≤ Y) :
    (g v).Carries (A.red v X) (B.red v Y) := h.arrow.carries v hl

end Wire

theorem fst :
    R.Wire (A.prod B) A (A.obj.fst B.obj) (fun v => (A.loc v).fst (B.loc v)) :=
  ⟨Kit.Law.fst (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx => hx.1⟩

theorem snd :
    R.Wire (A.prod B) B (A.obj.snd B.obj) (fun v => (A.loc v).snd (B.loc v)) :=
  ⟨Kit.Law.snd (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx => hx.2⟩

theorem inl :
    R.Wire A (A.prod B) (A.obj.inl B.obj) (fun v => (A.loc v).inl (B.loc v)) :=
  ⟨Kit.Law.inl (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx => ⟨hx,(B.base _).zero_mem⟩⟩

theorem inr :
    R.Wire B (A.prod B) (A.obj.inr B.obj) (fun v => (A.loc v).inr (B.loc v)) :=
  ⟨Kit.Law.inr (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx => ⟨(A.base _).zero_mem,hx⟩⟩

theorem incl (X h) :
    R.Wire (A.sub X h) A X.incl (fun v => (A.red v X).incl) :=
  ⟨Law.incl (R:=R) A.coat.label X ((A.good_iff X).mp h),fun _ _ hx => hx⟩

theorem proj (X h) :
    R.Wire A (A.quot X h) X.proj (fun v => (A.red v X).proj) :=
  ⟨Law.proj (R:=R) A.coat.label X ((A.good_iff X).mp h),
    fun _ x hx => ⟨x,hx,rfl⟩⟩

theorem eval {ι : Type} [Finite ι] (X : ι → W.Bundle) (i) :
    R.Wire (Bundle.pi X) (X i) (Obj.eval (fun j => (X j).obj) i)
      (fun v => Tower.eval (fun j => (X j).loc v) i) :=
  ⟨Law.eval (R:=R) (fun j => (X j).coat.label) i, fun _ _ hx => hx i trivial⟩

theorem single {ι : Type} [Finite ι] [DecidableEq ι] (X : ι → W.Bundle) (i) :
    R.Wire (X i) (Bundle.pi X) (Obj.single (fun j => (X j).obj) i)
      (fun v => Tower.single (fun j => (X j).loc v) i) := by
  refine ⟨Law.single (R:=R) (fun j => (X j).coat.label) i, ?_⟩
  intro v x hx j _
  change Tower.single (fun j => (X j).loc v) i x j ∈ (X j).base v
  by_cases e : j = i
  · subst j; rwa [Tower.single_apply_same]
  rw [Tower.single_apply_of_ne e]; exact ((X j).base v).zero_mem

theorem transport {G} (e : A.face.Iso G) :
    ∃ c : W.Coat G, R.Wire A c.bundle e.cold.hom (fun v => (e.hot v).hom) ∧
      R.Wire c.bundle A e.cold.symm.hom (fun v => (e.hot v).symm.hom) := by
  let L (v) := (e.hot v).lat (A.coat.origin v)
  let z : (A.reset A.coat.origin).Iso (G.reset L) :=
    ⟨e.cold,e.hot,e.red,fun v => (e.hot v).apply_mem_lat _⟩
  obtain ⟨b,h,h'⟩ := Law.transport (R:=R) A.coat.label z
  refine ⟨⟨L,?_,b⟩,⟨h,fun v x hx => (e.base v x).mpr hx⟩,⟨h',?_⟩⟩
  · filter_upwards [A.coat.near] with v hv
    ext y
    obtain ⟨x,rfl⟩ := (e.hot v).bijective.2 y
    unfold L
    rw [Tower.Iso.apply_mem_lat, ← hv]
    exact e.base v x
  · intro v y hy
    apply (e.base v _).mp
    simpa using! hy


variable {R A B}

theorem Wire.prod {C : W.Bundle} {f f' g g'}
    (h : R.Wire A B f g) (h' : R.Wire A C f' g') :
    R.Wire A (B.prod C) (f.prod f') (fun v => (g v).prod (g' v)) := by
  have h := ((R.inl B C).comp h).add ((R.inr B C).comp h')
  convert h using 1
  · exact Obj.Hom.ext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm
  · exact funext fun _ => Tower.Hom.ext fun _ =>
      Prod.ext (add_zero _).symm (zero_add _).symm

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness

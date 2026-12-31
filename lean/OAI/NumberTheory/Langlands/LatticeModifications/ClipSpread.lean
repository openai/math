module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClipLoan

/-! # Spreading the outer and inner indices of a sample -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Samples

open _root_.CategoryTheory DG

variable {ι κ I J : Type} {L : Lab ι} {M : Lab κ}
    {U : UFrame I} {V : UFrame J}
    {G : Graph} {T : I → Graph} {S : DGCat.{0}}
    {B : Catalog U L} {d : ∀ i, G.Dap (T i)} {x : G.Rep S.Obj}
    {y : ∀ i, (T i).Rep (B.C i).Obj} {F : S ⟶ B.book.C}

/-- Postcompose along reindexing and row maps. -/
theorem spread (s : B.Samples d x y F)
    {C : Catalog V M} (v : C.bup.Valid)
    {r : J → I} (t : Graph.Dap.Total V.f (fun i => d (r i)))
    {k : ∀ i, B.C (r i) ⟶ C.C i} {K}
    (h : B.bup.Via C.bup r k K) :
    C.Samples (fun i => d (r i)) x (fun i => (y (r i)).post (k i).h) (F ≫ K) :=
  ((h.issues s.issues).change (lenient v)
    (t.fill_post (fun i => y (r i)) _)).iso
    (fun _ => ⟨Iso.refl _⟩) ⟨(x.postIso (F.hComp K)).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Samples

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open DG _root_.CategoryTheory Lab _root_.Filter

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

variable {I J I' : Type} {M : Machine J} {U : UFrame I} {S : I → Type}
    {V : UFrame I'} {T : I' → Type} {p : ∀ i, S i → J}

abbrev fan (p : ∀ i, S i → J) (r : I' → I)
    (f : ∀ i, T i → S (r i)) (x : Sigma T) := p (r x.1) (f x.1 x.2)

variable (c : Clippings U M p)
  (r : V.Reindex U) {f : ∀ i, T i → S (r i)}
  (d : Clippings V (M.retake (fan p r f)) Sigma.mk)

abbrev RowSpread (i) :=
  (c.row (r i)).Reprise (f i) (d.row i)

structure Spread : Prop where
  flat : c.flat.Reprise (fan p r f) d.flat
  row : ∀ᶠ i in V.f, c.RowSpread r d i

variable {c r d}

namespace Spread

variable (l : c.Spread r d)

def clip (x : c.Clip) : d.Clip where
  grain := x.grain.retake (fan p r f) x.grain.width
  width i := x.width (r i)
  grown := l.flat.grown x.grown
  eligible := (l.row.and (r.tendsto.eventually x.eligible)).mono fun _ v =>
    v.1.grown v.2

def graph : c.grove.graph.Map d.grove.graph where
  obj := l.clip
  map a := ⟨_,l.flat.legal a.legal _ _⟩

variable {D : Type} [AddCommGroup D] (eff : D → Prop)

def seeds : (c.grove.seeds eff).Map (d.grove.seeds eff) :=
  l.graph.box (.id _)

theorem forget :
    (l.seeds eff).comp (d.forget eff) =
      (c.forget eff).comp (l.flat.seeds eff) := by
  unfold Graph.Map.comp
  apply congrArg
  funext x y e
  cases e <;> rfl

def overlap {C : Type*} [Category* C] {i}
    (j : c.RowSpread r d i) (z : ((d.row i).grove.seeds eff).Rep C) :
    Graph.Dap.Overlap ((d.lift eff i).pre (l.seeds eff)) (c.lift eff (r i))
      z (z.pre (j.seeds eff)) where
  iso _ _ _ := Iso.refl _
  nat e _ _ _ _ _ _ := by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    cases e <;> rfl

end Spread

theorem Valid.total_reindex (a : c.Valid) (r : V.Reindex U)
    {D : Type} [AddCommGroup D] (eff : D → Prop) :
    Graph.Dap.Total V.f (fun i => c.lift eff (r i)) :=
  ⟨fun x => r.tendsto.eventually ((a.total eff).ok x),
    fun e => r.tendsto.eventually ((a.total eff).has e)⟩

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
    {ι : Type} {L : Lab ι} {B : Catalog V L} {X : DGCat.{0}}

theorem Spread.samples (l : c.Spread r d)
    (a : c.Valid) (b : d.Valid) (v : B.bup.Valid)
    {x : (d.flat.grove.seeds eff).Rep X.Obj}
    {y : ∀ i, ((d.row i).grove.seeds eff).Rep (B.C i).Obj} {F}
    (s : d.Samples B x y F)
    {z : ∀ i, ((c.row (r i)).grove.seeds eff).Rep (B.C i).Obj}
    (e : ∀ᶠ i in V.f, ∀ h : c.RowSpread r d i,
      Nonempty (z i ≅ (y i).pre (h.seeds eff))) :
    B.Samples (fun i => c.lift eff (r i))
      ((x.pre (l.flat.seeds eff)).pre (c.forget eff)) z F := by
  change B.Samples (fun i => c.lift eff (r i))
    (x.pre ((c.forget eff).comp (l.flat.seeds eff))) z F
  rw [← l.forget eff]
  exact s.restrict v (l.seeds eff) (b.total _) (a.total_reindex r eff)
    ((l.row.and e).mono fun _ h => ⟨(l.overlap eff h.1 _).congr (h.2 h.1).some.symm⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

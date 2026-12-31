module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-! # The compact color bath -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
open Filter Rates _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}
  {U : UFrame I} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

open FieldSetup Supply Terrain

variable {f : Face} {k : ℕ}

structure Bath (r : Station I l y) (U : UFrame I) (f : Face) (k : ℕ)
    (C : Set S.clock.Color) : Prop where
  comp : IsCompact C
  good : ∀ t ∈ C, Ordered o.p (y k) false t
  eventual : ∀ᶠ i in U.f, ∀ c ∈ f, (r.s i).side c = false ∧ (r.s i).color c ∈ C

omit [VelocityKit] in
lemma bath {T : I → Terrain l y} {t} (cl : Climate U f T t)
    (slot : f.slots = {k}) (side : ∀ c ∈ f, t.side c = false)
    (op : IsOpen {t | Ordered o.p (y k) false t})
    (z : I → Badge → ℕ) :
    ∃ C, Bath (land T t z) U f k C := by
  let s := t.colors '' (f : Set Col)
  have c : IsCompact s := (Set.finite_mem_finset f).image _ |>.isCompact
  have sub : s ⊆ {t | Ordered o.p (y k) false t} := by
    rintro _ ⟨x,hx,rfl⟩
    have e : x.1 ∈ f.slots := Finset.mem_image_of_mem _ hx
    rw [slot,Finset.mem_singleton] at e
    subst k
    rw [← side _ hx]
    exact cl.chamber x hx
  obtain ⟨C,comp,incl,good⟩ := exists_compact_between c op sub
  refine ⟨_,comp,good,(eventually_all_finset _).mpr ?_⟩
  intro x hx
  filter_upwards [cl.side x hx,(cl.colors x hx).eventually
    (mem_interior_iff_mem_nhds.mp (incl ⟨x,hx,rfl⟩))] with i s m
  exact ⟨s.trans (side x hx),m⟩

variable [ShellAPI] {C : Set S.clock.Color}

lemma Bath.mobile (a : Bath r U f k C)
    (slots : A.slots = {k}) (face : ∀ b ∈ A, b.col ∈ f)
    (kin : l.Kinematics) (det : l.Detection) (valid : ∀ i, (o.out i).choir.Valid) :
    Mobile r A U := by
  filter_upwards [a.eventual] with i hi x w hw
  refine Station.cut_reframe kin det hw (D := (o.out i).vox) (valid i) _ _ _ _ _ ?_
  intro b hb
  have e : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  rw [slots, Finset.mem_singleton] at e
  obtain ⟨s,c⟩ := hi b.col (face b hb)
  rw [s,e]
  exact a.good _ c

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool

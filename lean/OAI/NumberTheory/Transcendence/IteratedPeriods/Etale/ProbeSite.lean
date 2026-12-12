module

public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Lefschetz.Space
public import OAI.NumberTheory.Transcendence.Lefschetz.Collapse
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Sites of pointed topological probes

Charts are spaces over a fixed base. The points of the site are pointed,
compact Hausdorff spaces contracting to their marked point. A contravariant
complex on the charts defines a sheaf by restriction to the probes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Betti

structure PointedProbe (B : Type) [TopologicalSpace B] where
  space : SpaceOver B
  [compact : CompactSpace space.X]
  [hausdorff : T2Space space.X]
  point : space.X
  collapses : Collapses point

attribute [instance] PointedProbe.compact PointedProbe.hausdorff

variable {B : Type} [TopologicalSpace B]

instance (p : PointedProbe B) : ContractibleSpace p.space.X := p.collapses.contractibleSpace

abbrev probeSite (B : Type) [TopologicalSpace B] : Site where
  Obj := SpaceOver B
  pt := PointedProbe B
  ptOver U p := p.space ⟶ U
  map f _ x := x ≫ f
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited p := ⟨p.space, ⟨𝟙 _⟩⟩
  refine_pair {p} {_ _} x y := ⟨p.space, 𝟙 _, x, y, rfl, rfl⟩
  refine_eq {_ _} _ _ {p} x h := ⟨p.space, 𝟙 _, x, rfl, h⟩

def probeGenerator (p q : PointedProbe B) (f : p.space ⟶ q.space) : (probeSite B).Gen q p where
  on x := f ≫ x
  nat _ _ := rfl


lemma isSheafMap_of_generators {A : (probeSite B).pt → Type*} {D : (probeSite B).pt → Type*}
    (a : Sheets A) (d : Sheets D) (g : ∀ p, A p → D p)
    (hg : ∀ (p q : PointedProbe B) (f : p.space ⟶ q.space) x,
      (probeGenerator p q f).act d (g q x) = g p ((probeGenerator p q f).act a x)) :
    a.Map d g := by
  intro U s hs
  apply d.locality
  intro q x
  refine ⟨q.space, 𝟙 _, x, rfl, ?_⟩
  obtain ⟨V,y,t,ht,e⟩ := d.exists_good (g q (s q x))
  have E : ∀ (p : PointedProbe B) (f : p.space ⟶ q.space), t p (f ≫ y) = g p (s p (f ≫ x)) := by
    intro p f
    rw [← show (probeGenerator p q f).act d (t q y) = t p (f ≫ y) from
      (probeGenerator p q f).act_good ht y, e, hg, (probeGenerator p q f).act_good hs x]
    rfl
  change d.Good (U := q.space) (fun p f => g p (s p (f ≫ x)))
  rw [← show (fun (p : PointedProbe B) (f : p.space ⟶ q.space) => t p (f ≫ y)) =
    fun p f => g p (s p (f ≫ x)) from funext fun p => funext (E p)]
  exact ht.res y

universe v

structure ProbeComplex (B : Type) [TopologicalSpace B] where
  complex : SpaceOver B → Cx.{v}
  restrict {U V} : (U ⟶ V) → (complex V ⟶ₖ complex U)
  restrict_id (U) : restrict (𝟙 U) = .id _
  restrict_comp {U V W} (f : U ⟶ V) (g : V ⟶ W) :
    restrict (f ≫ g) = (restrict f).comp (restrict g)

namespace ProbeComplex

variable (N : ProbeComplex B)

abbrev ProbeValues (U : SpaceOver B) (i : ℤ) :=
  ∀ p : PointedProbe B, (p.space ⟶ U) → (N.complex p.space).E i

def restrictToProbes (U : SpaceOver B) (i : ℤ) : (N.complex U).E i →+ N.ProbeValues U i where
  toFun x _ f := (N.restrict f).f i x
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' x y := funext fun _ => funext fun _ => map_add _ x y

lemma restrictToProbes_comm (U : SpaceOver B) (i : ℤ) (x)
    (p q : PointedProbe B) (f : p.space ⟶ q.space) (g : q.space ⟶ U) :
    (N.restrict f).f i (N.restrictToProbes U i x q g) = N.restrictToProbes U i x p (f ≫ g) := by
  change _ = (N.restrict (f ≫ g)).f i x
  rw [restrict_comp]
  rfl

def sheets (i : ℤ) : Sheets (S := probeSite B) (fun p => (N.complex p.space).E i) where
  Good {U} s := ∀ (p q : PointedProbe B) (f : p.space ⟶ q.space) (g : q.space ⟶ U),
    (N.restrict f).f i (s q g) = s p (f ≫ g)
  res {_ _} h {_} hs p q f g := hs p q f (g ≫ h)
  locality h p q f g := by
    obtain ⟨V,y,i,rfl,e⟩ := h q g
    exact e p q f y

  exists_good {q} x := ⟨q.space, 𝟙 _, _, N.restrictToProbes_comm q.space i x, by
    change (N.restrict (𝟙 q.space)).f i x = x; rw [N.restrict_id]; rfl⟩
  local_eq {_ _ _} hs ht {q} g e := ⟨q.space, 𝟙 _, g, rfl, fun p f =>
    (hs p q f g).symm.trans ((congrArg _ e).trans (ht p q f g))⟩

abbrev sheaf : CxSh (probeSite B) where
  stalk p := N.complex p.space
  sheets := N.sheets
  additive _ := {
    zero _ _ _ _ _ := map_zero _
    add := fun {_ s t} hs ht p q f g =>
      (map_add _ (s q g) (t q g)).trans (congrArg₂ _ (hs p q f g) (ht p q f g))
    neg := fun {_ s} hs p q f g => (map_neg _ (s q g)).trans (congrArg _ (hs p q f g)) }
  d_map h := fun {_ s} hs p q f g =>
    ((N.restrict f).comm h (s q g)).symm.trans (congrArg _ (hs p q f g))

lemma actCx_eq_restrict (p q : PointedProbe B) (f : p.space ⟶ q.space) :
    (probeGenerator p q f).actCx N.sheaf = N.restrict f := by
  refine Cx.Hom.ext fun i x => ?_
  obtain ⟨U,g,s,hs,rfl⟩ := (N.sheets i).exists_good x
  exact ((probeGenerator p q f).act_good hs g).trans (hs p q f g).symm

end ProbeComplex

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

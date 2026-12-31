module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Route

/-!
# Pushforward of bundles to the base
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {P : Sheet D S} {Q : Sheet D T}

variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {σ : Sheeting G S} {τ : Sheeting G T}

abbrev FrameRep (G : Type) [Group G] [TopologicalSpace G]
    (ι : Type) [Fintype ι] [DecidableEq ι] := G →ₜ* FrameGL ι

namespace FrameRep

variable (ρ : FrameRep G ι) (ρ' : FrameRep G j)

/-- The singleton-sheet case of Intertwines. -/
def Intertwines (m : Matrix j ι ℂ) : Prop := ∀ g, m * (ρ g).val = (ρ' g).val * m

def single : SheetRep (1 : Sheeting G Unit) ι where
  mat := ⟨fun g _ => ρ g, continuous_pi fun _ => ρ.continuous⟩
  mat_one _ := map_one ρ
  mat_mul _ _ _ := map_mul ρ _ _

theorem single_surjective : Function.Surjective
    (single (G := G) (ι := ι)) := by
  intro V
  let r : FrameRep G ι := {
    toFun g := V.mat g ()
    continuous_toFun := (continuous_apply ()).comp V.mat.continuous
    map_one' := V.mat_one ()
    map_mul' _ _ := V.mat_mul _ _ () }
  exact ⟨r, SheetRep.ext (fun _ _ => rfl)⟩

theorem single_intertwines (m) :
    ρ.single.Intertwines ρ'.single (fun _ => m) ↔ ρ.Intertwines ρ' m :=
  ⟨fun h g => h g (), fun h g _ => h g⟩

end FrameRep


def TransLaw.single (M : TransLaw D (FrameGL ι)) :
    SheetBundle (TransLaw.trivial D (Shuffle Unit)) ι where
  mat f := ⟨fun x _ => M.trans f x, continuous_pi fun _ => (M.trans f).continuous⟩
  mat_id _ _ _ := M.trans_id ..
  mat_comp _ _ _ _ := M.trans_comp ..

theorem FrameRep.single_bundle (ρ : FrameRep G ι) (L : TransLaw D G) :
    ρ.single.bundle L = (L.push ρ).single := rfl

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

namespace SheetBundle

/-- Bundle pushforward: total on the direct sum over sheets. -/
def flat (B : SheetBundle P ι) : TransLaw D (FrameGL (S × ι)) := B.cabin.push Cabin.flat

variable {B : SheetBundle P ι} {C : SheetBundle P j} {C' : SheetBundle P n}

def Hom.flat (a : Hom B C) : Hom B.flat.single C.flat.single where
  val X := ⟨fun x _ => route _root_.id (a.val X x),
    continuous_pi fun _ => route_continuous (.const _) (a.val X).continuous⟩
  natural f x _ := Cabin.natural (B.cabin.trans f x) (C.cabin.trans f x)
    rfl _ _ (a.natural f x)

theorem Hom.id_flat (B : SheetBundle P ι) : (id B).flat = id B.flat.single :=
  Hom.ext (by funext X; exact ContinuousMap.ext (fun _ => funext fun _ => route_one))

theorem Hom.comp_flat (a : Hom B C) (b : Hom C C') :
    (b.comp a).flat = b.flat.comp a.flat :=
  Hom.ext (by funext X; exact ContinuousMap.ext (fun x =>
    funext fun _ => (route_mul _root_.id (b.val X x) _root_.id (a.val X x)).symm))


/-- Copy entries to a further cover. -/
def replicate (B : SheetBundle P ι) (r : SheetMap Q P) :
    Hom B.flat.single (B.reindex r).flat.single where
  val X := ⟨fun x _ => copies ι (r.val X x), continuous_pi fun _ =>
    ((r.locally X).comp (copies ι)).continuous⟩
  natural f x _ := Cabin.replicate (B.cabin.trans f x) ((B.reindex r).cabin.trans f x)
    _ _ (r.natural f x) (fun _ => rfl)

theorem pull_flat (B : SheetBundle P ι) (F : DisplayMap E D) :
    (B.pull F).flat = B.flat.pull F := rfl

end SheetBundle

namespace SheetRep

/-- Pushforward of a sheet representation. For a transitive sheet this is
induction in direct sum coordinates. -/
def flat (V : SheetRep σ ι) : FrameRep G (S × ι) := Cabin.flat.comp V.cabin

theorem flat_apply (V : SheetRep σ ι) (g) (t b s a) :
    (V.flat g).val (t,b) (s,a) = if σ g s = t then (V.mat g s).val b a else 0 :=
  Cabin.total_apply (V.cabin g) ..

theorem flat_eval {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (V : SheetRep σ ι) (g) (v : S × ι → M) (s b) :
    ∑ z, (V.flat g).val (σ g s,b) z • v z =
      ∑ a, (V.mat g s).val b a • v (s,a) := by
  have e := route_eval (fun t => (σ g)⁻¹ t) (fun t => (V.mat g ((σ g)⁻¹ t)).val)
    v (σ g s) b
  simp at e; exact e


theorem bundle_flat (V : SheetRep σ ι) (L : TransLaw D G) :
    (V.bundle L).flat = L.push V.flat := rfl

theorem Intertwines.flat {V : SheetRep σ ι} {W : SheetRep σ j}
    {m} (h : V.Intertwines W m) : V.flat.Intertwines W.flat (route _root_.id m) :=
  fun g => Cabin.natural (V.cabin g) (W.cabin g) rfl _ _ (h g)

theorem replicate (V : SheetRep σ ι) {r} (h : SheetEquivariance τ σ r) :
    V.flat.Intertwines (V.reindex h).flat (copies ι r) :=
  fun g => Cabin.replicate (V.cabin g) ((V.reindex h).cabin g) r r (h g) (fun _ => rfl)

-- Both are compatible with bundle association definitionally, using
-- FrameRep.single_intertwines to regard FrameRep intertwiners as singleton-sheet maps.

end SheetRep
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Probe.Show

/-! # Probe-valued lights -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Filter Probe

variable {σ : Type}

def probeHigh (d : σ → ℕ) : Filter (Line ℚ d) := map (bundle d) atTop

namespace Metal

variable (M : Metal)

abbrev probe (d : σ → ℕ) := Probe.cat ℚ d M.C

/-- Price-heart-valued. -/
def ok (X : M.C.Obj) : Prop := M.price.Ioc (-1/2) (-1/2 + 1) X

abbrev portrait (d : σ → ℕ) : Portrait (Line ℚ d) (M.probe d).Obj M.C.Obj where
  high := probeHigh d
  view := (Probe.panel ℚ d M.C).flip
  ok := M.ok

abbrev tariff [PricingAPI] [Fintype σ] (m : M.Good) (d : σ → ℕ) :
    (σ → ℂ) → Price (M.probe d).triCat :=
  Probe.price d ⟨M.price, m.complete⟩

end Metal

/-- A light is just an enhanced map (up to iso) to a probe.
Its evaluations on seeds are described with `Roll.Frame`. -/
abbrev Light (C : DGCat.{0}) (M : Metal) (d : σ → ℕ) := C ⟶ M.probe d

namespace Light

variable {C : DGCat.{0}} [Stable C] {M : Metal} {d : σ → ℕ}

/-- At one probe price. -/
structure Glows [Fintype σ] (j : Light C M d) (p : Price C.triCat) (z : σ → ℂ) (r : ℝ) : Prop where
  shows : ∀ [PricingAPI] (m : M.Good), j.Shows p (M.tariff m d z) r

/-- Along every light position over the tube of a board L. -/
def Shines {ι : Type} [Fintype σ] (j : Light C M d)
    (L : Lab ι) (s : Lab.Stencil σ ι)
    (p : (ι → ℂ) → Price C.triCat) (r : ℝ) : Prop :=
  ∀ ⦃z⦄, z ∈ (Lab.orthant σ).tube → s.route z ∈ L.tube →
    Glows j (p (s.route z)) z r

variable {G : Graph}

/-- Agreement on all live evaluations and arrows indicated by a Roll. -/
abbrev Draws (j : Light C M d) (R : Roll G (Line ℚ d) M.C.Obj)
    (g : G.Rep C.Obj) :=
  (M.portrait d).Draws R (g.post j.h)

end Light

/-- Seam: tested reps faithful on positive tails. -/
class PrismLaw : Prop where
  clean {σ : Type} [Fintype σ] (d : σ → ℕ) {M : Metal} (m : M.Good) :
    (M.portrait d).Clean

namespace Light

variable {C D : DGCat.{0}} {M N : Metal} {d : σ → ℕ}
  {j : Light C M d} {G : Graph}

abbrev post (j : Light C M d) (F : M.C ⟶ N.C) :
    Light C N d :=
  j ≫ F.diag (shape ℚ d)

section
-- Faster unification of composite rep/post components
set_option backward.isDefEq.lazyProjDelta false

theorem draws_post {R} {g : G.Rep C.Obj}
    (h : Draws j R g) (F : M.C ⟶ N.C) :
    Draws (post j F) (R.post F.h) g := by
  refine ⟨(h.some.post F.h).ofIso ?_⟩
  let i := Graph.Rep.postIso g (j.hComp (F.diag (shape ℚ d)))
  let k := Graph.Rep.postIso (g.post j.h) (postPanel d F)
  exact Graph.Rep.isoPost i _ ≪≫ k

theorem draws_comp {k : Light D M d} {R} {y : G.Rep D.Obj}
    (h : Draws k R y) {F : C ⟶ D} {g : G.Rep C.Obj}
    (a : Nonempty (g.post F.h ≅ y)) :
    Draws (F ≫ k) R g := by
  let i := Graph.Rep.postIso g (F.hComp k)
  let q := i ≪≫ Graph.Rep.isoPost a.some k.h
  exact ⟨h.some.ofIso (Graph.Rep.isoPost q _)⟩

end

variable [Stable C] [Stable D] [Fintype σ]
variable {r s : ℝ}

theorem Glows.post [ComparisonAPI] {p z} (h : Glows j p z r)
    (hz : z ∈ upper) (m : M.Good)
    {F : M.C ⟶ N.C} (a : F.Shows M.price N.price s) :
    Glows (Light.post j F) p z (r * s) :=
  ⟨fun n => (h.shows m).trans (shows_diag d m.complete n.complete a hz)⟩

theorem Glows.comp {k : Light D M d} {p q z} (h : Glows k q z s)
    {F : C ⟶ D} (a : F.Shows p q r) :
    Glows (F ≫ k) p z (r * s) :=
  ⟨fun m => a.trans (h.shows m)⟩

variable {ι : Type} {L : Lab ι} {t : Lab.Stencil σ ι}
  {p : (ι → ℂ) → Price C.triCat}

theorem Shines.post [ComparisonAPI] (h : Shines j L t p r)
    (m : M.Good) {F : M.C ⟶ N.C} (a : F.Shows M.price N.price s) :
    Shines (Light.post j F) L t p (r * s) :=
  fun _ hz u => (h hz u).post hz m a

theorem Shines.comp {k : Light D M d} {q}
    (h : Shines k L t q s) {F : C ⟶ D}
    (a : ∀ ⦃z⦄, z ∈ L.tube → F.Shows (p z) (q z) r) :
    Shines (F ≫ k) L t p (r * s) :=
  fun _ hz u => (h hz u).comp (a u)

end Light
end OAI.NumberTheory.Langlands.LatticeModifications

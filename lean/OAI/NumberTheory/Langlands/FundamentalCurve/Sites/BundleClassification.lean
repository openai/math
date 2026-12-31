module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Linearization
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Change
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frames
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Inflation

/-!
# Bundle classification
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {G H K J : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group J] [TopologicalSpace J]
variable {σ : Sheeting G S} {τ : Sheeting K T} {s : S} {t : T}
variable {i : H →ₜ* G} {k' : J →ₜ* K}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]

/-!
Generic classification used in standard:bundles, span:comparison, over:quotient.
We spell out results rather than using functor categories.

On the base, finite covers are classified by sheetings as in SheetAPI.
Take a transitive (connected) one, in associated frames. Frame existence and
independence is Frames. On this cover:

* For representations on sheets, V ↦ V.bundle L with all morphisms is an equivalence:
  bundle_read and bundle_essSurj.
* Composing with the equivalence with representations of the stabilizer (Fiber),
  we obtain the classification also spelled out here.
* This includes also linearized bundles (apply again to products) compatibly;
  see Linearization for the bijection on linearizations itself.
* Functoriality with respect to group change, covers, and base change is explicit:
  fiber_change; reindex_bundle; Change. Pushforward in Flat.
-/

namespace CrossSection

variable [IsTopologicalGroup G] (c : CrossSection σ s)

def associate (p : IsSheetStab σ s i) (ρ : FrameRep H ι) (L : TransLaw D G) :=
  (c.spread p ρ).bundle L

end CrossSection

namespace Universal

variable [IsTopologicalGroup G] [Finite S]
variable {L : TransLaw D G}

theorem fiber_essSurj [IsSite D] (u : Universal L) (c : CrossSection σ s)
    (p : IsSheetStab σ s i) (B : SheetBundle (L.push σ) ι) :
    ∃ ρ : FrameRep H ι, Nonempty ((c.associate p ρ L).Gauge B) := by
  obtain ⟨V, ⟨a⟩⟩ := u.bundle_essSurj B
  exact ⟨V.fiber p, ⟨a.comp ((c.spread_fiber p V).gauge L)⟩⟩


variable (c : CrossSection σ s) (p : IsSheetStab σ s i)
variable (ρ : FrameRep H ι) (τ : FrameRep H j)

omit [Finite S] in
theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CrossSection.spread_rep (t) :
    (c.spread p ρ).mat (c.rep t) s = 1 :=
  ((c.spread_iff p ρ _).mp rfl).2 t

/-- Full faithfulness: exactly constant matrices intertwining the fiber reps.
Composition/identity respected immediately since morphisms are matrices in frames. -/
theorem fiber_read (u : Universal L)
    (a : (c.associate p ρ L).Hom (c.associate p τ L)) :
    ∃! m, ∃ h : ρ.Intertwines τ m, (c.spread_intertwines p h).hom L = a := by
  obtain ⟨v,⟨hv,ev⟩,-⟩ := u.bundle_read a
  have h : ρ.Intertwines τ (v s) := by
    intro g
    simpa [p.fixes, CrossSection.spread] using hv (i g) s
  have val X x t : a.val X x t = v s := by
    have eq : a.val X x t = v t := congrArg (fun b => b.val X x t) ev.symm
    rw [eq]
    simpa [c.send, c.spread_rep] using hv (c.rep t) s
  refine ⟨v s, ⟨h, SheetBundle.Hom.ext ?_⟩, ?_⟩
  · funext X; exact ContinuousMap.ext fun x => funext fun t => (val X x t).symm
  rintro m ⟨hm,em⟩
  obtain ⟨X,⟨x⟩⟩ := u.hasTest
  exact (congrArg (fun b => b.val X x s) em).trans (val X x s)


/-- Invariant metrics are constant positive Hermitian forms, uniquely. -/
theorem fiber_metric (u : Universal L) (a : (c.associate p ρ L).Metric) :
    ∃! m, (∀ h, carryForm (ρ h) m = m) ∧ (∀ X x t, a.val X x t = m) := by
  obtain ⟨v,⟨hv,ev⟩,-⟩ := u.metric_read a
  have fixed h : carryForm (ρ h) (v s) = v s := by
    simpa [p.fixes, CrossSection.spread] using hv (i h) s
  have val X x t : a.val X x t = v s := by
    have eq : a.val X x t = v t := congrArg (fun b => b.val X x t) ev.symm
    rw [eq]
    simpa [c.send, c.spread_rep] using (hv (c.rep t) s).symm
  obtain ⟨X,⟨x⟩⟩ := u.hasTest
  exact ⟨v s, ⟨fixed,val⟩, fun _ h => (h.2 X x s).symm.trans (val X x s)⟩

end Universal

/-- The converse. -/
def CrossSection.metric [IsTopologicalGroup G]
    (c : CrossSection σ s) (p : IsSheetStab σ s i) (ρ : FrameRep H ι)
    {m} (h : ∀ x, carryForm (ρ x) m = m) (L : TransLaw D G) :
    (c.associate p ρ L).Metric :=
  have hv : (c.spread p ρ).Preserves (fun _ => m) := fun _ _ => h _
  hv.metric L

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

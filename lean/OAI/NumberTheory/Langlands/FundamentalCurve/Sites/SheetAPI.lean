module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification

/-!
# Classification of finite locally constant sets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
/-!
A finite étale cover in this stack setting means finite locally constant sheaf of sets.
We use the frame definition: with model finite set S this is a torsor under the discrete
permutation group (as coefficient sheaf). Since our sites with a universal transport are
connected, it suffices to use constant degree. In fact any rank, i.e. a compatible family
of locally constant functions to Nat, is constant by Universal.fixed for the trivial action.

A frame on every test gives a sheet description; all our covers admit such frames. Therefore
we define arrows in these frames: locally constant maps of finite sets intertwining transport.
Similarly throughout for vector bundles.
-/

variable {G S T : Type} [Group G] [TopologicalSpace G]
variable {P P' : Sheet D S}

abbrev SheetTorsor (D : Display k) (S : Type) := Torsor D (Shuffle S)

/-- Connected cover: inhabited somewhere and all clopen partitions are constant.
Here the site itself already has a test point, so inhabited reduces to nonempty S. -/
def SheetConnected (P : Sheet D S) : Prop :=
  Nonempty S ∧ ∀ a : SheetMap P (TransLaw.trivial D (Shuffle Bool)),
    ∃ b, ∀ X x s, a.val X x s = b

def SheetTransitive (σ : Sheeting G S) : Prop :=
  Nonempty S ∧ ∀ s t : S, ∃ g : G, σ g s = t

namespace TransLaw.Hom
variable {L M : TransLaw D G}

@[simps] def refl (L : TransLaw D G) : L.Hom L where
  val _ := .const _ 1
  natural _ _ := by simp

@[simps] def symm [IsTopologicalGroup G] (a : L.Hom M) : M.Hom L where
  val X := (a.val X)⁻¹
  natural _ _ := by simp [inv_mul_eq_iff_eq_mul, ← mul_assoc, a.natural]

end TransLaw.Hom

theorem SheetMap.change_iso (a : P.Hom P') :
    (change a.symm).comp (change a) = id P ∧ (change a).comp (change a.symm) = id P' := by
  constructor <;> ext <;> simp

theorem SheetConnected.change (h : SheetConnected P) (a : P.Hom P') : SheetConnected P' := by
  refine ⟨h.1, fun b => ?_⟩
  obtain ⟨c, hc⟩ := h.2 (b.comp (.change a))
  exact ⟨c, fun X x s => by simpa using hc X x ((a.val X x)⁻¹ s)⟩

variable {L : TransLaw D G}

namespace Universal

theorem sheet_object (h : Universal L) (Q : SheetTorsor D S) :
    ∃ σ : Sheeting G S, Nonempty (Q.Frame (L.push σ)) :=
  h.versal Q

theorem sheet_essSurj [IsSite D] (h : Universal L) (P : Sheet D S) :
    ∃ σ : Sheeting G S, Nonempty ((L.push σ).Hom P) := by
  obtain ⟨σ,⟨a⟩⟩ := h.sheet_object P.torsor
  exact ⟨σ, ⟨a.change P.frame⟩⟩

variable {σ : Sheeting G S} {τ : Sheeting G T}

/-- All maps are constant equivariant matrices of sheets. -/
theorem sheet_read (h : Universal L) (a : SheetMap (L.push σ) (L.push τ)) :
    ∃! f, ∃ hf : SheetEquivariance σ τ f, hf.sheet L = a := by
  let : TopologicalSpace (S → T) := ⊥
  have : DiscreteTopology (S → T) := ⟨rfl⟩
  let A : ActOn G (S → T) := {
    ap g f s := τ g (f ((σ g)⁻¹ s))
    ap_one _ := by ext; simp
    ap_mul _ _ _ := by ext; simp
    continuous := by
      have c : Continuous (fun p : G × (S → T) => (σ p.1, τ p.1, p.2)) :=
        (σ.continuous.comp continuous_fst).prodMk
          ((τ.continuous.comp continuous_fst).prodMk continuous_snd)
      exact ((locallyDiscrete c).comp (fun p s => p.2.1 (p.2.2 (p.1⁻¹ s)))).continuous }
  let b : L.Section A := {
    val X := ⟨a.val X, (a.locally X).continuous⟩
    natural := by
      intro X Y g x
      ext s
      simpa [TransLaw.push_trans] using (a.natural g x ((σ (L.trans g x))⁻¹ s)).symm }
  obtain ⟨f, ⟨hf,he⟩, _⟩ := h.fixed A b
  have eqv : SheetEquivariance σ τ f := by
    intro g s
    simpa [A] using congrFun (hf g).symm (σ g s)
  refine ⟨f, ⟨eqv, SheetMap.ext (by funext X x; exact (he X x).symm)⟩, ?_⟩
  obtain ⟨X, ⟨x⟩⟩ := h.hasTest
  rintro g ⟨hg,e⟩
  exact (congrArg (fun c => c.val X x) e).trans (he X x)

theorem sheet_connected (h : Universal L) (σ : Sheeting G S) :
    SheetConnected (L.push σ) ↔ SheetTransitive σ := by
  constructor
  · intro hc
    refine ⟨hc.1, fun s t => ?_⟩
    classical
    let f (y : S) : Bool := decide (∃ g : G, σ g s = y)
    have hf : SheetEquivariance σ 1 f := by
      intro g y
      change f (σ g y) = f y
      simp only [f, decide_eq_decide]
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨g⁻¹*z, by simp [hz]⟩
      · rintro ⟨z,rfl⟩
        exact ⟨g*z, by simp⟩
    obtain ⟨b,hb⟩ := hc.2 (hf.sheet L)
    obtain ⟨X,⟨x⟩⟩ := h.hasTest
    have hs : f s = true := decide_eq_true ⟨1, by simp⟩
    have ht : f t = true := ((hb X x t).trans (hb X x s).symm).trans hs
    exact of_decide_eq_true ht
  · rintro ⟨⟨s⟩, htr⟩
    refine ⟨⟨s⟩, fun a => ?_⟩
    change SheetMap (L.push σ) (L.push (1 : Sheeting G Bool)) at a
    obtain ⟨f, ⟨hf,rfl⟩,_⟩ := h.sheet_read a
    refine ⟨f s, fun _ _ y => ?_⟩
    obtain ⟨g,rfl⟩ := htr s y
    exact hf g s

end Universal
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

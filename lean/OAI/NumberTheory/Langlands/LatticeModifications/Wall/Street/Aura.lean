module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Door
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Key
import OAI.NumberTheory.Langlands.LatticeModifications.Affine

/-!
# Activation along a carrier
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable {X Y : Space R.k} {D : Setting R} {O : Layer S}

/-- Activated at precision `k` along a carrier `U` in the special fiber. -/
def Aura (i : R.I) (r : Reading D O) (aim : D.Stone → R.JAll)
    (p : X ⟶ O.sp) (U : Set X.Pt) (k : ℕ∞) : Prop :=
  ∀ ⦃Y : Space R.k⦄, Charted Y → ∀ f : Y ⟶ X, (∀ y, ptMap f y ∈ U) →
    ∃ g : Y ⟶ Door R k, Echo i r aim (f ≫ p) g

variable {i : R.I} {r : Reading D O} {aim : D.Stone → R.JAll}
 {p : X ⟶ O.sp} {k : ℕ∞}

section
variable [ChartedAPI R.k]

private lemma glue {ι : Type} {Z : ι → Space R.k}
    (f : ∀ j, Z j ⟶ X) (hx : Charted X) (open_ : ∀ j, OpenImm (f j))
    (cover : ∀ x, ∃ j, x ∈ Set.range (ptMap (f j)))
    (lit : Lit r p)
    (parts : ∀ j, ∃ g : Z j ⟶ Door R k, Echo i r aim (f j ≫ p) g) :
    ∃ g : X ⟶ Door R k, Echo i r aim p g := by
  choose g hg using parts
  have square (u v : ι) :
      pb.fst (f u) (f v) ≫ g u = pb.snd (f u) (f v) ≫ g v := by
    apply Echo.unique ((hg u).pull _)
    · rw [← Category.assoc, pb.condition, Category.assoc]
      exact (hg v).pull _
    · exact (hx.openImm (open_ u)).pb (hx.openImm (open_ v)) hx _ _
    · exact (lit.pull _).pull _
  obtain ⟨m,hm⟩ := (ZarJoint.of_open open_ cover).exists_desc g
    (fun u v _ x y e => congrArg (·.app ⟨(x,y),e⟩) (square u v))
  refine ⟨m, ?_⟩
  intro x
  obtain ⟨j,h⟩ := cover (point x (IsLocalRing.closedPoint _))
  obtain ⟨y,rfl⟩ := (open_ j).exists_lift_localRing x h
  have := hg j
  rw [← hm j] at this
  exact this y

lemma Aura.union {U V : Set X.Pt} (hu : Aura i r aim p U k) (hv : Aura i r aim p V k)
    (cu : IsClosed U) (cv : IsClosed V) (d : Disjoint U V)
    (lit : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, ptMap f y ∈ U ∪ V) → Lit r (f ≫ p)) :
    Aura i r aim p (U ∪ V) k := by
  intro Y hy f hf
  let W : Bool → Set X.Pt := fun
    | false => Uᶜ
    | true => Vᶜ
  let z (b) := Y.onSet (ptMap f ⁻¹' W b)
  have o (b) : OpenImm (z b).ι := by
    refine openImm_onSet (IsOpen.preimage (continuous_ptMap _) ?_)
    cases b
    · exact cu.isOpen_compl
    · exact cv.isOpen_compl
  apply glue _ hy o _ (lit f hf)
  · have ne (b) (x) : ptMap f (ptMap (z b).ι x) ∈ W b := by
      change ptMap (z b).ι x ∈ ptMap f ⁻¹' W b
      exact (range_ptMap_onSet _).subset ⟨x,rfl⟩
    intro b
    rw [← Category.assoc]
    have c := hy.openImm (o b)
    cases b
    · exact hv c _ (fun x => ptMap_comp _ _ x ▸ (hf _).resolve_left (ne false x))
    · exact hu c _ (fun x => ptMap_comp _ _ x ▸ (hf _).resolve_right (ne true x))
  · intro x
    simp only [z, range_ptMap_onSet, Set.mem_preimage]
    by_cases hx : ptMap f x ∈ U
    · exact ⟨true, fun h => Set.disjoint_left.mp d hx h⟩
    · exact ⟨false,hx⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

module
-- OAI.NumberTheory.EllipticRank: sparse station scratch coordinate.
public import OAI.NumberTheory.RankCircuits.Glaze.Scene
public import OAI.NumberTheory.RankCircuits.Glaze.Ribbon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
variable (z : Archive)

namespace HaloLights

open NumberField

section
variable {S I E P Q : Type}

/-- Reorder lanes. -/
private def split : (S × E × P) × I ≃ S × (I × E) × P where
  toFun := fun ((s,e,p),i) => (s,(i,e),p)
  invFun := fun (s,(i,e),p) => ((s,e,p),i)
  left_inv _ := rfl
  right_inv _ := rfl

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Finite S] [Finite I] [Finite E] [Finite P]

def dot (κ : P → Q) (F : InfinitePlace K → I → I)
    (i : InfinitePlace K × S × (I × E) × P) : (InfinitePlace K × I) × Q :=
  ((i.1,F i.1 i.2.2.1.1), κ i.2.2.2)

private lemma replicate {u δ ε : ℝ} (F : InfinitePlace K → I → I) (A : Matrix I I K)
    (M : Matrix (S × (I × E) × P) (S × (I × E) × P) K)
    (κ : P → Q)
    (me : M = Pas.bundle (fun _ => Pas.strand P (Pas.strand E A)))
    (h : ∀ v, Lantern u δ ε (fun i j => F v i = F v j) (A.map v.embedding)) :
    Lantern (u+1) δ ε (fun i j => dot κ F (InfinitePlace.mk i.2,i.1) =
      dot κ F (InfinitePlace.mk j.2,j.1)) (render M) := by
  classical
  apply lantern_render (P := fun i j => dot κ F i = dot κ F j)
  intro v
  have e : M.map v.embedding = Glaze.tile split (fun _ => A.map v.embedding) := by
    rw [me]
    apply tile_of
    · rintro ⟨s,e,p⟩ ⟨t,f,q⟩ i j h
      by_cases st : s=t
      · by_cases pq : p=q
        · have ef : e ≠ f := by rintro rfl; exact h (by rw [st,pq])
          simp [split,Pas.bundle_apply,Pas.strand_apply,st,pq,ef]
        simp [split,Pas.bundle_apply,Pas.strand_apply,st,pq]
      simp [split,Pas.bundle_apply,st]
    · rintro ⟨s,e,p⟩ i j; simp [split,Pas.bundle_apply,Pas.strand_apply]
  rw [e]
  refine lantern_tile split ?_
  rintro ⟨s,e,p⟩
  exact (h v).widen fun i j g => Prod.ext (Prod.ext rfl g) rfl

end

/-- Keys, including scratch. -/
abbrev ScreenPoint := Pixel z.E ×ᵢ Scratch

@[internal] def beam (F : Glaze.Rule z.E) : z.main.coords ⟶ᵢ ScreenPoint z :=
  ★(fun i => dot (fun p => p.1.2.2) F (InfinitePlace.mk i.2,i.1))

open Station.Scope

theorem glow (F : Glaze.Rule z.E) (A : ActorMat z.E) (h : Spots F A) :
    Glow (glazeCap + 1) (1/(pencilWidthN:ℝˢ)) (-((pencilWidthN:ℝˢ)^2)/4)
      (beam z F) (z.main.exposed (z.mainLift (awaken z.E A))) := by
  have f : HFinite (Actor z.E) := inferInstance
  have g : HFinite (Leaf.EPR z.E) := inferInstance
  have m : HFinite (Pack z.E) := inferInstance
  have n : HFinite z.Spect := inferInstance
  have v := z.main.complex
  standardize with h f g m n v
  apply replicate F A
  · rfl
  exact h
open Harp

lemma cost (a : Note z.E) :
    z.main.price (z.mainLift (noteMat a)) ≺ₐ[gS.v] hiSlot.mu := by
  unfold Params.price
  trop [NF.price_nonneg (z.mainLift (noteMat a)),
    z.mainLift_clone.price (noteMat a), price_note a]

lemma dark (a : Note z.E) (F : Glaze.Rule z.E) (h : Spots F (icon a))
    {x : z.High.Pt} (k : z.Projected (beam z F) x) :
    (z.walk x).leak (z.main.ver hiSlot (z.mainLift (noteMat a))) (z.walk x) = 0 := by
  have e : z.scope.pay = z.main.n * hiSlot.mu := rfl
  refine z.walk_glow k (cost z a) ?_ ?_ ?_ ?_ (glow z F _ h)
  all_goals trop

end HaloLights
end OAI.NumberTheory.RankCircuits.Archive

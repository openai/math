module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving

/-!
# Pulling labels back along a surjection

Change setting without changing geometry. The second-slot projection
in a spire will be used exactly like the first: it takes the joint
label, returns a single-slot label, and *we still evaluate on the
first string*. Comparison to an evaluation on the second string
will be separate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R}

structure Setting.View (E D : Setting R) where
  project : E.Stone → D.Stone
  continuous : Continuous project
  surjective : Function.Surjective project
  smul (j : R.JAllᵐᵒᵖ) (d) : project (j • d) = j • project d

variable {D E : Setting R} {O : Layer S}

def Reading.relabel (r : Reading D O) (v : E.View D) : Reading E O where
  pick x d := r.pick x (v.project d)
  base x d := r.base x _
  map f x d := r.map f x _
  reframe x d a ha := r.reframe x _ a ha
  shift x d j := by rw [v.smul]; exact r.shift ..
  lc x y := (r.lc x y).preimage v.continuous
  surj x y h := by
    obtain ⟨d,e⟩ := r.surj x y h
    obtain ⟨b,rfl⟩ := v.surjective d
    exact ⟨b,e⟩

namespace Model

variable {F : FieldOver R.toGround} {C : Scene S F} {T : Trait S}
variable (M : Model O T) (r : Reading D O) (v : E.View D) (t : unitBall F.K)

lemma arrived_relabel (p d x) :
    M.Arrived (r.relabel v) t p d x ↔ M.Arrived r t p (v.project d) x :=
  ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2,h.3⟩⟩

lemma measure_relabel (p d) :
    M.measure (r.relabel v) t p d = M.measure r t p (v.project d) := by
  have e := propext (existsUnique_congr (M.arrived_relabel r v t p d))
  by_cases ht : 0 < -Real.log ‖t‖
  · by_cases h : ∃! x, M.Arrived (r.relabel v) t p d x
    · obtain ⟨x,hx⟩ := h.exists
      rw [measure_spec ht h hx,
        measure_spec ht (e ▸ h) ((M.arrived_relabel ..).mp hx)]
      rfl
    rw [measure,dite_eq_left ht,dite_eq_right h,measure,dite_eq_left ht,dite_eq_right (e ▸ h)]
  rw [measure,dite_eq_right ht,measure,dite_eq_right ht]

lemma read_relabel (y : C.Strings) (d) :
    M.read (r.relabel v) t y d = M.read r t y (v.project d) := by
  have e : M.Reads (r.relabel v) t y d = M.Reads r t y (v.project d) := by
    funext m
    simp only [Reads,measure_relabel]
  unfold read
  rw [e]

end Model

namespace Ordnance

/-- Change setting. -/
abbrev retitle (A : Ordnance S) (E : Setting R) : Ordnance S := { A with D := E }

variable {A : Ordnance S}

abbrev Rig.relabel (X : A.Rig) (v : E.View A.D) : (A.retitle E).Rig :=
  ⟨X.O,X.r.relabel v,X.M,X.nice,X.loose,X.high⟩

variable {X Y : A.Rig}

def Rig.Arrow.relabel (f : X.Arrow Y) (v : E.View A.D) :
    (X.relabel v).Arrow (Y.relabel v) :=
  ⟨f.map,f.unit,fun _ _ x d => f.reads x (v.project d),f.equivariant⟩

lemma moves_relabel {f} (hf : f ∈ A.bunker.moves X Y) (v : E.View A.D) :
    f ∈ (A.retitle E).bunker.moves (X.relabel v) (Y.relabel v) := by
  obtain ⟨g,rfl⟩ := hf
  exact ⟨g.relabel v,rfl⟩

end Ordnance

namespace Setting

open Set

lemma exists_view (g : E.D → D.D)
    (hg : Function.Surjective g)
    (eqv : ∀ (j : R.JAllᵐᵒᵖ) x, g (j • x) = j • g x)
    (pl : ∀ s ∈ D.plaques.large, g ⁻¹' s ∈ E.plaques.large) :
    ∃ v : E.View D,
      ∀ d, v.project (E.plaques.diagram d) = D.plaques.diagram (g d) := by
  let r (s : D.plaques.large) : E.plaques.large := ⟨_,pl s.1 s.2⟩
  have e (d : E.D) : E.plaques.profile d ∘ r = D.plaques.profile (g d) := by
    funext s
    simp [Plaques.profile,r]
  have c : Continuous (fun f : E.plaques.large → Bool => f ∘ r) :=
    continuous_pi fun _ => continuous_apply _
  have maps : MapsTo (fun f => f ∘ r) (range E.plaques.profile) (range D.plaques.profile) := by
    rintro _ ⟨d,rfl⟩
    exact ⟨g d,(e d).symm⟩
  let F (x : E.Stone) : D.Stone := ⟨E.plaques.obs x ∘ r,maps.closure c x.2⟩
  have h (d) : F (E.plaques.diagram d) = D.plaques.diagram (g d) :=
    Subtype.ext (e d)
  have cf : Continuous F := D.plaques.inducing_obs.continuous_iff.mpr
    (c.comp E.plaques.inducing_obs.continuous)
  refine ⟨⟨F,cf,?_,?_⟩,h⟩
  · have sub : range D.plaques.diagram ⊆ range F := by
      rintro _ ⟨d,rfl⟩
      obtain ⟨d,rfl⟩ := hg d
      exact ⟨_,h d⟩
    exact fun x => closure_minimal sub (isCompact_range cf).isClosed
      (D.plaques.denseRange_diagram x)
  · intro j x
    refine Subtype.ext (funext fun s => ?_)
    change E.plaques.obs x (E.plaques.index j (r s)) =
      E.plaques.obs x (r (D.plaques.index j s))
    congr 1
    refine Subtype.ext (Set.ext fun d => ?_)
    change g (j • d) ∈ s.1 ↔ j • g d ∈ s.1
    rw [eqv]

end Setting

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

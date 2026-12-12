module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Holim
public import OAI.NumberTheory.Transcendence.Geo.Cx.ModCone

/-!
# Derived p-completion

Definition by derived limit of cones. Criterion to compute this limit by a different
tower. Uses a square of towers, showing the alternative system is also obtained by
taking a cofiber.

The comparison uses an explicit intermediate system of cones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable (p : ℕ)

namespace DerivedCompletion

abbrev stage (X : Cx) (n : ℕ) := X.modCone (p^n)
abbrev step (X : Cx) (n : ℕ) : stage p X (n+1) ⟶ₖ stage p X n :=
  modCone.reduce X (pow_succ _ _)
abbrev includeStage (X : Cx) (n : ℕ) : X ⟶ₖ stage p X n := cone.ι _

end DerivedCompletion

@[implicit_reducible] def DerivedCompletion (X : Cx) := holim (DerivedCompletion.step p X)

namespace DerivedCompletion

def ofCx (X : Cx) : X ⟶ₖ DerivedCompletion p X :=
  holim.lift _ (includeStage p X) (fun n => by
    unfold step modCone.reduce includeStage
    rw [cone.map_ι, Hom.comp_id])

variable {X : Cx} {Y : ℕ → Cx}
    (t : ∀ n, Y (n+1) ⟶ₖ Y n) (r : ∀ n, X ⟶ₖ Y n) (u : ∀ n, Y 0 ⟶ₖ Y n)

/-- The tower of squares testifying that `Y n` is the derived reduction modulo p^n:

    X  -- p^n --> X
    | r₀          | rₙ
    v             v
    Y₀ ----uₙ---> Yₙ

where Y₀ is acyclic and the squares are homotopy cartesian.

Vertical transitions in the tower: multiplication by p on the left column, identity
and t respectively on the right column. -/
structure Criterion : Prop where
  acyclic : (Y 0).Acyclic
  cart (n) : IsCart (p^n • Hom.id X) (r 0) (r n) (u n)
  proj (n) : (t n).comp (r (n+1)) = r n
  inc (n) : (t n).comp (u (n+1)) = (u n).comp (p • Hom.id _)

namespace Criterion
abbrev roof (n) := cone (u n)

variable {p t r u}

def trans (h : Criterion p t r u) (n) : roof u (n+1) ⟶ₖ roof u n :=
  cone.map _ _ (h.inc n).symm

def map (h : Criterion p t r u) (n) : stage p X n ⟶ₖ roof u n :=
  cone.map _ _ (h.cart n).comm.symm

def left (h : Criterion p t r u) : DerivedCompletion p X ⟶ₖ holim h.trans :=
  holim.map (step p X) h.trans h.map (fun n => by
    ext i x <;> simp [trans, map, step, modCone.reduce]
    exact congrArg (fun g => g.f i (cone.fst x)) (h.proj n))

def right (h : Criterion p t r u) : holim t ⟶ₖ holim h.trans :=
  holim.map _ _ (fun n => cone.ι (u n)) (fun n => by rw [trans, cone.map_ι])

/-- Canonical comparison by cones. -/
lemma comparison (h : Criterion p t r u) :
    h.left.Qiso ∧ h.right.Qiso ∧
    h.left.comp (ofCx p X) = h.right.comp (holim.lift t r h.proj) := by
  refine ⟨holim.qiso_map _ _ _ _ (fun n => ?_),
    holim.qiso_map _ _ _ _ (fun n => (cone.les (u n)).bijective_g_iff.mpr h.acyclic), ?_⟩
  · apply (iso_qiso (cone.iso (u n))).cancel_left
    unfold map
    rw [cone.iso_naturality]
    apply Hom.Qiso.comp _ (iso_qiso _)
    rw [Hom.qiso_shift]
    exact (h.cart n).qiso
  · unfold left right ofCx holim.map holim.lift
    ext i x
    apply fiber.ext
    · apply pi.ext
      intro n
      change (h.map n).f i ((cone.ι _).f i x) = (cone.ι (u n)).f i ((r n).f i x)
      exact congrArg (fun g => g.f i x) (cone.map_ι _ _ (h.cart n).comm.symm)
    · change (pi.map h.map).f (i-1) 0 = (pi.map (fun n => cone.ι (u n))).f (i-1) 0
      simp

end Criterion
end DerivedCompletion

open CategoryTheory

/-- Properties to carry the reduction comparison through additive operations. -/
structure ExactModel (F : Cx ⥤ Cx) : Prop where
  add {X Y} (f g : X ⟶ₖ Y) : F.map (f + g) = F.map f + F.map g
  shortExact {X Y Z} {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} :
    ShortExact f g → ShortExact (F.map f) (F.map g)
  qiso {X Y} {f : X ⟶ₖ Y} : f.Qiso → (F.map f).Qiso

end OAI.NumberTheory.Transcendence.Cx

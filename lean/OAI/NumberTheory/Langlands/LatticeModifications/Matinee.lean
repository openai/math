module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Codec
public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Meter

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

/-- Horizontal polynomial stamp. -/
structure Matinee {A : Ordnance S} {σ : Type} [Finite σ]
    (b : A.ChartBook σ) where
  dim : ℕ
  wage : List (σ → ℝ) → b.Stamp
  mass : (σ → ℂ) → ℝ

namespace Matinee
variable (F : Matinee b)

def showAt (X : A.Rig) (s) := spool F.dim (fun l => F.wage l X s)

structure Valid : Prop where
  trusted (l) : b.Trusted (F.wage l)
  reflects {X} : b.shelf.Active X → ∀ {s}, (b.q X).dir.Eligible s → ∀ l,
    runeAt 0 l (F.showAt X s) = F.wage l X s
  value {X} : b.shelf.Active X → ∀ {s y t r z x l m a},
    (orthant σ).NN y →
    (b.q X).dir.Cheap s t r ((b.q X).dir.old.vec y) →
    Box (orthant σ) y r z x l m a →
      ‖runeAt x l (F.showAt X s)‖ ≤ rateCap t l.length F.dim r m a * F.mass z

variable {F}

def Valid.meter (v : F.Valid) {X} (h : b.shelf.Active X) (x : σ → ℂ) (l : List (σ → ℝ)) :
    Meter (b.q X) where
  eval s := runeAt x l (F.showAt X s)
  blend {s t w z} e f g k := by
    have u : F.showAt X s = F.showAt X t + z • F.showAt X w := by
      refine rune_ext fun l' => ?_
      rw [map_add,map_smul,v.reflects h e,v.reflects h f,v.reflects h g]
      exact (v.trusted l').blend h e f g k
    rw [u,map_add,map_smul,smul_eq_mul]

lemma Valid.cap (v : F.Valid) {X} (h : b.shelf.Active X)
    {r z x l m a} (p : Box (orthant σ) 1 r z x l m a) (t) :
    (v.meter h x l).Cap t r (rateCap t l.length F.dim r m a * F.mass z) :=
  fun _ c => v.value h (orthant_nn.mpr (fun _ => zero_le_one)) c p

end Matinee
end OAI.NumberTheory.Langlands.LatticeModifications

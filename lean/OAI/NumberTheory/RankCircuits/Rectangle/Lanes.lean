/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX NumberField Classical

namespace Track

variable {K L J : Type} [Field K]

def coeff (x : K) : 𝓞 K :=
  if h : IsIntegral ℤ x then ⟨x,h⟩ else 0

theorem coe_coeff {x : K} (h : IsIntegral ℤ x) : (coeff x : K) = x := by
  simp [coeff, h]
  rfl

def verts (A : Matrix J L K) := A.map coeff

variable [Fintype L]

/-- The wire map corresponding to integral A. -/
def act (A : Matrix J L K) : (L → 𝓞 K) →+ (J → 𝓞 K) where
  toFun := (verts A).mulVec
  map_zero' := by simp
  map_add' := Matrix.mulVec_add _

theorem coe_act {A : Matrix J L K} (h : Integral A) (x : L → 𝓞 K) :
    (fun j => (act A x j : K)) = A.mulVec (fun i => x i) := by
  funext j
  simp [act, verts, Matrix.mulVec, dotProduct, coe_coeff (h _ _)]

end Track

namespace Kit
variable {K : Type} [Field K] [NumberField K]

def coord (k : Kit K) (L : Type) : (L → 𝓞 K) ≃+ (L × Arch K → ℤ) where
  toFun x i := k.b.equivFun (x i.1) i.2
  invFun y i := k.b.equivFun.symm (fun j => y (i,j))
  left_inv x := funext fun i => k.b.equivFun.symm_apply_apply (x i)
  right_inv y := funext fun i => congrFun (k.b.equivFun.apply_symm_apply (fun j => y (i.1,j))) i.2
  map_add' _ _ := by ext; simp

end Kit

abbrev Params.coords (z : Params) := z.L ×ᵢ z.k.arch

end OAI.NumberTheory.RankCircuits.Square

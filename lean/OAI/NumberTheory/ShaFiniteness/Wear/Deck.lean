module
public import OAI.NumberTheory.ShaFiniteness.Wear.Band
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.EllipticRank.Shield.API

/-!
# The Pascal deck
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield Pas

variable (u : Play) (g : Gauge u.d)

def pal : HP u.z.L (HFin g.J) := hpSub hpSnd g.port

def palIndex : Line u.z.L := ★[x := u.pal g](fun i => (x.get i).val)

def palE : zMat u.z.L := ★[x := u.pal g](Wear.E x)
def palF : zMat u.z.L := ★[x := u.pal g](Wear.F x)

theorem pal_inverse : u.palE g * u.palF g = 1 := by
  unfold palE palF
  standardize; exact Wear.inverse _

def palLabel : u.z.L ⟶ᵢ fixed Unit := ★(fun _ => ())

def palK : u.z.L ⟶ᵢ fixed ℤ := ★[x := u.palIndex g](fun i => (x i : ℤ))

def palRot : fixed Unit ⟶ᵢ u.z.k.Gal ⟶ᵢ u.z.k.K := ★(fun _ => g.h)

theorem palOrder (l r : Button) (d : ℕˢ)
    (h : ∀ i j, select (u.palIndex g) l i = std true → select (u.palIndex g) r j = std true →
      d ≤ u.palIndex g i - u.palIndex g j) :
    u.z.HasOrder (u.z.squareInt (zMask (select (u.palIndex g) l) * u.palF g))
      (u.z.squareInt (u.palE g * zMask (select (u.palIndex g) r))) u.palLabel (u.palK g) d := by
  unfold palE palF palK palLabel
  unfold palIndex at h ⊢
  standardize with h
  exact Wear.order_test _ _ _ d h

theorem palTensor (p : Nat.Primes) (j) :
    u.z.k.TensorUnit (std p) (u.palRot g j) := by
  unfold palRot
  standardize
  exact ⟨fun _ k => (k g.theta (fun v => (g.unit p v).le)).2,
    fun σ => g.h_unit σ p⟩

def deck (s : Stamp) (p : Nat.Primes) : Deck u.z.toPlates where
  s := lip s
  live := u.lip_live s
  p := std p
  has := u.has p
  index := u.palIndex g
  E := u.palE g
  F := u.palF g
  w := 1
  positive := zero_lt_one
  charge := by
    rw [show u.z.fare (std p) (Plates.hdigit (std p) 1) = 0 by
      unfold Params.fare; standardize; simp]
    trop
  undo := by
    unfold palE palF
    standardize; simp [Wear.undo]
  U := 1
  N := u.palE g
  B := u.palF g
  factor := mul_one _
  inverse := by
    rw [pal_inverse]
    standardize; simp
  upper := by
    standardize
    intro i j h
    by_cases e : i=j
    · exact e ▸ le_rfl
    exact (h (by simp [e])).elim
  lower := by
    unfold palE palIndex
    standardize; exact Wear.lower _
  J := fixed Unit
  f := u.palRot g
  label := u.palLabel
  k := u.palK g
  tensor := u.palTensor g p
  order := u.palOrder g

end OAI.NumberTheory.ShaFiniteness.Init.Play

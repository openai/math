/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Volume

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

@[reducible] def Rod (I J : Type) := ∀ c : A.Chip, c.Vec I →ₗ[c.P.T] c.Vec J

variable {A} {I J K : Type}
namespace Rod

variable (r s : A.Rod I J)

def hit {c : A.Chip} (x : c.Vec I) : c.Vec J := r c x
def pull (Y : A.Land J) : A.Land I := fun c => (Y c).comap (r c)
def send (X : A.Land I) : A.Land J := fun c => (X c).map (r c)

def comp (t : A.Rod J K) (u : A.Rod I J) : A.Rod I K :=
  fun c => (t c).comp (u c)
def id : A.Rod I I := fun _ => .id
def zero : A.Rod I J := 0
def add (r s : A.Rod I J) : A.Rod I J := r+s
def sub (r s : A.Rod I J) : A.Rod I J := r-s

end Rod

/-- Positive u shift. -/
def time (d : A.Chip → ℕ) : A.Rod I I :=
  fun c => c.P.U ^ d c • LinearMap.id


end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {I J K : NSA.Obj.{0}}

@[internal] def rods (p : HPrime) (I J : NSA.Obj.{0}) :=
  ★[A := z.atlas p](A.Rod I J)

abbrev Rod p I J := (z.rods p I J).El
abbrev Pen p := z.Rod p z.L z.L

variable {c : z.Cell p}

@[internal] def time (d : z.Pulse p) : z.Rod p I I := ★(Atlas.time d)


namespace Rod
variable {z} (r : z.Rod p I J) {X : z.Land p I} {Y : z.Land p J}

@[internal] def hit (x : z.vec c I) : z.vec c J := ★(Atlas.Rod.hit r x)

@[internal] def pull (Y : z.Land p J) : z.Land p I := ★(Atlas.Rod.pull r Y)
@[internal] def send (X : z.Land p I) : z.Land p J := ★(Atlas.Rod.send r X)

@[internal] def comp (t : z.Rod p J K) (r : z.Rod p I J) : z.Rod p I K := ★(Atlas.Rod.comp t r)
@[internal] def id : z.Rod p I I := ★(Atlas.Rod.id)
instance : Zero (z.Rod p I J) := ⟨★(Atlas.Rod.zero)⟩
instance : Add (z.Rod p I J) := ⟨fun a b => ★(Atlas.Rod.add a b)⟩
instance : Sub (z.Rod p I J) := ⟨fun a b => ★(Atlas.Rod.sub a b)⟩

section
variable (s : z.Rod p I J) (x y : z.vec c I)

@[simp] lemma hit_zero : r.hit (0 : z.vec c I) = 0 := by standardize; exact map_zero (r c)
@[simp] lemma hit_add : r.hit (x+y) = r.hit x + r.hit y := by
  standardize; exact map_add (r c) x y
@[simp] lemma hit_sub : r.hit (x-y) = r.hit x - r.hit y := by
  standardize; exact map_sub (r c) x y

@[simp] lemma comp_hit (t : z.Rod p J K) : (t.comp r).hit x = t.hit (r.hit x) := by standardize; rfl
@[simp] lemma id_hit : id.hit x = x := by standardize; rfl

@[simp] lemma zero_hit : (0 : z.Rod p I J).hit x = 0 := by standardize; rfl
@[simp] lemma add_hit : (r+s).hit x = r.hit x + s.hit x := by standardize; rfl
@[simp] lemma sub_hit : (r-s).hit x = r.hit x - s.hit x := by standardize; rfl

end

lemma vol (X : z.Land p I) (Y : z.Land p J) :
    z.vol (r.pull Y) X = z.vol Y (r.send X) := by
  unfold Params.vol
  congr 1; funext c
  unfold density
  congr 2
  standardize
  exact congrArg (fun n : ℕ => Real.log n * c.P.factor) (rix_comap (r c) (X c) (Y c))

@[simp] lemma holds_pull {x : z.vec c I} : x ∈ₗ r.pull Y ↔ r.hit x ∈ₗ Y := by standardize; rfl
lemma holds_send {y : z.vec c J} : y ∈ₗ r.send X ↔ ∃ x, x ∈ₗ X ∧ r.hit x = y := by
  standardize; rfl

@[internal] def Sends (X : z.Land p I) (Y : z.Land p J) :=
  ∀ ⦃c : z.Cell p⦄ ⦃x : z.vec c I⦄, x ∈ₗ X → r.hit x ∈ₗ Y

lemma pull_iff : X ≤ r.pull Y ↔ r.Sends X Y := by simp [Land.le_iff,Sends]
lemma send_iff : r.send X ≤ Y ↔ r.Sends X Y := by simp [Land.le_iff,Sends,holds_send]
lemma into (X) : r.Sends X (r.send X) := r.send_iff.mp le_rfl
lemma from_pull (Y) : r.Sends (r.pull Y) Y := r.pull_iff.mp le_rfl


lemma adjoint : GaloisConnection r.send r.pull :=
  fun _ _ => r.send_iff.trans r.pull_iff.symm

lemma send_mono : Monotone r.send := r.adjoint.monotone_l
lemma pull_mono : Monotone r.pull := r.adjoint.monotone_u

lemma send_sup (X X') : r.send (X ⊔ X') = r.send X ⊔ r.send X' := r.adjoint.l_sup
lemma pull_inf (Y Y') : r.pull (Y ⊓ Y') = r.pull Y ⊓ r.pull Y' := r.adjoint.u_inf

variable {r}
lemma Sends.pull (h : r.Sends X Y) : X ≤ r.pull Y := r.pull_iff.mpr h
lemma Sends.send (h : r.Sends X Y) : r.send X ≤ Y := r.send_iff.mpr h
lemma Sends.to {Z} (h : r.Sends X Y) (l : Y ≤ Z) : r.Sends X Z :=
  r.send_iff.mp (h.send.trans l)
lemma Sends.on {W} (h : r.Sends X Y) (l : W ≤ X) : r.Sends W Y :=
  r.pull_iff.mp (l.trans h.pull)

end Rod

lemma time_sends (d : z.Pulse p) (X : z.Land p I) : (z.time d).Sends X X := by
  standardize; exact fun c x => (X c).smul_mem _

lemma time_natural (d : z.Pulse p) (r : z.Rod p I J) (x : z.vec c I) :
    r.hit ((z.time d).hit x) = (z.time d).hit (r.hit x) := by
  standardize; exact (r c).map_smul _ _


end Params
end OAI.NumberTheory.RankCircuits.Square

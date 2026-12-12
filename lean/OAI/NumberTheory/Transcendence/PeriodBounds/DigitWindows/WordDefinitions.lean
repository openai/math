module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.EvaluationRows
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DigitPair

/-!
# Word dictionary
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open scoped Matrix
open PairedData

section
variable [Digit]
local notation "p" => Digit.val

/-- Matrix gates on short bands. Real and complex lattices.
Copies: false-real, true-imaginary; the latter pairs with a minus sign. -/
structure Effects (I J : Type) [Fintype I] [Fintype J]
    (K L : Region) : Prop where
  circle (x : Word K) : QZ.ofZMod _ x = QZ.mk (x.val / (p ^ K.len : ℕ))
  real (x w : Columns I K) :
    (serial I K).char x w = QZ.ofZMod _ (x ⬝ᵥ w)
  signed (x w : CTag I K) :
    (stereo I K).char x w = QZ.ofZMod _
      ((fun i => x (i,false)) ⬝ᵥ (fun i => w (i,false))
       - (fun i => x (i,true)) ⬝ᵥ (fun i => w (i,true)))
  transpose (a b : PairedData) (f : a.W →+ b.W) (x : b.X) (w : a.W) :
    a.char (a.tr b f x) w = b.char x (f w)
  lower (h : L.len ≤ K.len) (x : Columns I K) (i : I) :
    (fall I K L x i).val = (x i).val % p ^ L.len
  upper (h : L.len ≤ K.len) (x : Columns I L) (i : I) :
    (rise I L K x i).val = p ^ (K.len - L.len) * (x i).val
  cut :
    tr (serial I K) (serial I L) (fall I K L) = rise I L K ∧
    tr (serial I L) (serial I K) (rise I L K) = fall I K L
  ccut :
    tr (stereo I K) (stereo I L) (fall _ K L) = rise _ L K ∧
    tr (stereo I L) (stereo I K) (rise _ L K) = fall _ K L
  gate (M : Matrix J I (Word K)) :
    (∀ x, op M x = M *ᵥ x) ∧
    tr (serial I K) (serial J K) (op M) = op Mᵀ
  cgate (M : Matrix J I (Word K)) :
    (∀ x j b, cop M x (j,b) = op M (fun i => x (i,b)) j) ∧
    tr (stereo I K) (stereo J K) (cop M) = cop Mᵀ ∧
    tr (serial (I × Bool) K) (serial (J × Bool) K) (cop M) = cop Mᵀ
  reduction (M : Matrix J I (PadicInt p)) :
    opP K M = op (dropP K M) ∧
    copP K M = cop (dropP K M) ∧
    (dropP K M)ᵀ = dropP K Mᵀ
  integral (M : Matrix J I ℤ) :
    opP K (M.map (Int.castRingHom _)) = opZ K M ∧
    copP K (M.map (Int.castRingHom _)) = copZ K M ∧
    dropP K (M.map (Int.castRingHom _)) = dropZ K M
  natural (M : Matrix J I (PadicInt p)) :
    (∀ x, fall _ K L (opP K M x) = opP L M (fall _ K L x)) ∧
    (∀ x, rise _ L K (opP L M x) = opP K M (rise _ L K x))

/-- Replicas, apply to the serial or stereo PairedData. -/
structure Echoes (H : Type) [Fintype H]
    (d : PairedData) (g : d.W → d.W) (f : d.X → d.X) : Prop where
  dual (x : d.X) (w : d.W) : d.char (f x) w = d.char x (g w)
  formula (x : H → d.X) (w : H → d.W) :
    (pi fun _ : H => d).char x w = ∑ h, d.char (x h) (w h)
  copies (x : H → d.X) (w : H → d.W) :
    (pi fun _ : H => d).char (f ∘ x) w =
      (pi fun _ : H => d).char x (g ∘ w)

structure ActionRules (I : Type) [Fintype I] [DecidableEq I]
    (K : Region) (g : GL I (Word K)) (H : Type) [Fintype H] : Prop where
  inverse (x : Columns I K) : op g⁻¹.val (op g.val x) = x
  cinverse (x : CTag I K) : cop g⁻¹.val (cop g.val x) = x
  apply (x) : contra (Word K) g x = op g⁻¹.valᵀ x
  capply (x) : ccontra (Word K) g x = cop g⁻¹.valᵀ x
  real : Echoes H (serial I K) (op g⁻¹.val) (contra (Word K) g)
  signed : Echoes H (stereo I K) (cop g⁻¹.val) (ccontra (Word K) g)
  unsigned : Echoes H (serial (I × Bool) K) (cop g⁻¹.val) (ccontra (Word K) g)
  pointwise (x) (i : I) (h : H) :
    contra (H → Word K) g x i h = contra (Word K) g (fun j => x j h) i
  cpointwise (x) (i : I × Bool) (h : H) :
    ccontra (H → Word K) g x i h = ccontra (Word K) g (fun j => x j h) i

end

/-- *Arithmetic estimates* §5.1: digit arithmetic, matrix dictionary,
also GL-action conventions for *p-adic Schanuel*. -/
def WordBook : Prop :=
  WordClaim ∧
  (∀ [Digit] (I J : Type) [Fintype I] [Fintype J] (K L : Region), Effects I J K L) ∧
  (∀ [Digit] (I : Type) [Fintype I] [DecidableEq I]
     (K : Region) (g : GL I (Word K)) (H : Type) [Fintype H],
    ActionRules I K g H)

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

module

public import OAI.NumberTheory.Langlands.PPLength
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear structure on signed additive lengths
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {S : RawPP C} {X : C} {G H : Type} [AddCommGroup G] [AddCommGroup H]

@[ext] theorem ext {L K : S.Length G} (h : ∀ {X} (p : S.pred X), L p = K p) : L = K := by
  have : @L.val = @K.val := funext fun _ => funext fun p => h p
  cases L; cases K; cases this; rfl

/-- Apply a homomorphism to length values. -/
def post (L : S.Length G) (φ : G →+ H) : S.Length H where
  val p := φ (L p)
  bot := by simp
  add f p := by rw [L.add f p, map_add]

@[simp] theorem post_val (L : S.Length G) (φ : G →+ H) (p : S.pred X) :
    L.post φ p = φ (L p) := rfl

instance : Zero (S.Length G) := ⟨{ val := fun _ => 0, bot := rfl, add := by simp }⟩

instance : Neg (S.Length G) :=
  ⟨fun L => { val := fun p => -L p, bot := by simp,
              add := fun f p => by rw [L.add f p, neg_add] }⟩

instance : Add (S.Length G) where
  add L K := {
    val := fun p => L p + K p
    bot := by simp
    add := fun f p => by rw [L.add f p, K.add f p, add_add_add_comm]
  }

instance : Sub (S.Length G) where
  sub L K := {
    val := fun p => L p - K p
    bot := by simp
    add := fun f p => by rw [L.add f p, K.add f p, add_sub_add_comm]
  }

variable {R : Type*}

instance [DistribSMul R G] : SMul R (S.Length G) :=
  ⟨fun a L => L.post (DistribSMul.toAddMonoidHom G a)⟩

theorem val_injective :
    Function.Injective (fun L : S.Length G => fun X p => L.val (X := X) p) :=
  fun _ _ h => ext fun {X} p => congrFun (congrFun h X) p

instance : AddCommGroup (S.Length G) :=
  Function.Injective.addCommGroup _ val_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_val (p : S.pred X) : (0 : S.Length G) p = 0 := rfl
@[simp] theorem add_val (L K : S.Length G) (p : S.pred X) : (L + K) p = L p + K p := rfl
@[simp] theorem sub_val (L K : S.Length G) (p : S.pred X) : (L - K) p = L p - K p := rfl
@[simp] theorem neg_val (L : S.Length G) (p : S.pred X) : (-L) p = -L p := rfl

@[simp] theorem smul_val [DistribSMul R G] (r : R) (L : S.Length G) (p : S.pred X) :
    (r • L) p = r • L p := rfl


instance [Semiring R] [Module R G] : Module R (S.Length G) :=
  Function.Injective.module R
    (AddMonoidHom.mk' (fun L : S.Length G => fun X p => L.val (X := X) p) (fun _ _ => rfl))
    val_injective (fun _ _ => rfl)

@[simp] theorem sum_val {ι : Type*} (t : Finset ι) (L : ι → S.Length G) (p : S.pred X) :
    (∑ i ∈ t, L i) p = ∑ i ∈ t, L i p :=
  map_sum (AddMonoidHom.mk' (fun K : S.Length G => K p) (fun _ _ => rfl)) _ _

end OAI.NumberTheory.Langlands.RawPP.Length

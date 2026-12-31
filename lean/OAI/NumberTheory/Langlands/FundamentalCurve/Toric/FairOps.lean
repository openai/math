module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fair
import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-!
# Fair recodings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open FinLaw Real
variable {A B C D : Type}
variable [Finite A] [Finite B] [Finite C] [Finite D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

lemma one_le_size (A : Type) [Finite A] [Nonempty A] : (1:ℝ) ≤ Nat.card A := by
  exact_mod_cast Nat.card_pos (α := A)

lemma volumeRate_nonneg {w : ℝ} (hw : 0 ≤ w) (A : Type) [Finite A] [Nonempty A] :
    0 ≤ volumeRate w A := mul_nonneg hw (Real.log_nonneg (one_le_size _))

namespace Fair

lemma id : Fair (fun x : A => x) := map_id _

lemma equiv (e : A ≃ B) : Fair (fun x => e x) := map_unif_equiv _

lemma unique [Subsingleton B] (f : A → B) : Fair f :=
  eq_unif_of_const _ (by intro a b; rw [Subsingleton.elim a b])

lemma fst : Fair (fun x : A × B => x.1) := map_unif_fst
lemma snd : Fair (fun x : A × B => x.2) := map_unif_snd

lemma comp_iff {f : A → B} (hf : Fair f) (g : B → C) :
    Fair (fun a => g (f a)) ↔ Fair g := by
  rw [Fair, Fair, ← map_map _ f g, hf]

lemma comp {f : A → B} {g : B → C} (hg : Fair g) (hf : Fair f) :
    Fair (fun a => g (f a)) := (hf.comp_iff g).mpr hg

lemma prod {f : A → B} {g : C → D} (hf : Fair f) (hg : Fair g) :
    Fair (Prod.map f g) := by
  change (unif (A × C)).map (fun z => (f z.1, g z.2)) = unif _
  rw [unif_prod, map_prod, hf, hg, ← unif_prod]

lemma expect {f : A → B} (h : Fair f) (g : B → ℝ) :
    (unif A).expect (fun a => g (f a)) = (unif B).expect g := by
  rw [← expect_map, h]

lemma slice {f : A × B → C} (h : ∀ a, Fair (fun b => f (a,b))) : Fair f := by
  apply ext_expect
  intro g
  rw [unif_prod, expect_map, expect_prod]
  rw [show (fun a => (unif B).expect (fun b => g (f (a,b)))) =
        fun _ => (unif C).expect g from funext fun a => (h a).expect g, expect_const]

lemma slice' {f : A × B → C} (h : ∀ b, Fair (fun a => f (a,b))) : Fair f :=
  ((equiv (.prodComm B A)).comp_iff f).mp (slice h)

end Fair
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

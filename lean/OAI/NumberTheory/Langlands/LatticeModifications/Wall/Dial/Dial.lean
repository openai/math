module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Peak

/-!
# Chamber price lists

The admissibility convention does not prevent setting any interior
positive price: augment by another direction if necessary (subject of
course to pricing for the estimates).
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Dial

open Lab Shape.Rattle.Hdr

variable {R : Roster} {S : Shape R} {σ τ : Type}

def Positive (d : Dial S σ) :=
  ∀ ⦃x⦄, 0 ≤ x → x ≠ 0 → S.ValidWidth (d.width x)

lemma Valid.positive {d : Dial S σ} (h : d.Valid) : d.Positive :=
  fun _ => h.valide

def concat (d : Dial S σ) (e : Dial S τ) : Dial S (σ ⊕ τ) :=
  ⟨d.width.comp (forkArm Sum.inl) + e.width.comp (forkArm Sum.inr)⟩

lemma concat_width (d : Dial S σ) (e : Dial S τ) (w) :
    (d.concat e).width w = d.width (w ∘ Sum.inl) + e.width (w ∘ Sum.inr) := rfl

lemma concat_first [Finite σ] (d : Dial S σ) (e : Dial S τ) :
    d.Includes (d.concat e) firstArm where
  nonneg hw := by
    rw [rx_firstArm]
    rintro (i|i)
    · exact hw i
    · exact le_rfl
  lit _ n := by
    rw [rx_firstArm]
    exact fun t => n (funext fun i => congrFun t (Sum.inl i))
  equals w := by
    rw [rx_firstArm,concat_width,show firstArm (τ := τ) w ∘ Sum.inr = 0 from rfl,
      map_zero,add_zero]
    rfl

lemma concat_second [Finite τ] (d : Dial S σ) (e : Dial S τ) :
    e.Includes (d.concat e) secondArm where
  nonneg hw := by
    rw [rx_secondArm]
    rintro (i|i)
    · exact le_rfl
    · exact hw i
  lit _ n := by
    rw [rx_secondArm]
    exact fun t => n (funext fun i => congrFun t (Sum.inr i))
  equals w := by
    rw [rx_secondArm,concat_width,show secondArm (σ := σ) w ∘ Sum.inl = 0 from rfl,
      map_zero,zero_add]
    rfl

lemma Positive.concat {d : Dial S σ} {e : Dial S τ} (h : d.Positive) (k : e.Positive) :
    (d.concat e).Positive := by
  intro x hx n
  rw [concat_width]
  by_cases l : x ∘ Sum.inl = 0
  · rw [l,map_zero,zero_add]
    apply k (fun i => hx _)
    intro r
    apply n
    funext i
    cases i
    · exact congrFun l _
    · exact congrFun r _
  by_cases r : x ∘ Sum.inr = 0
  · rw [r,map_zero,add_zero]
    exact h (fun i => hx _) l
  exact (h (fun i => hx _) l).partialWidth.add_full (k (fun i => hx _) r)

lemma Valid.concat [Finite σ] {d : Dial S σ} {e : Dial S τ}
    (h : d.Valid) (k : e.Positive) :
    (d.concat e).Valid where
  nonempty := h.nonempty.map Sum.inl
  valide p := h.positive.concat k p
  reaches := by
    obtain ⟨w,t,x,l⟩ := h.reaches
    exact ⟨w,t,_,((d.concat_first e).equals x).trans l⟩

def onePrice (w : S.Panel → ℝ) : Dial S Unit :=
  ⟨{ toFun := fun x => x () • w
     map_add' := fun _ _ => add_smul ..
     map_smul' := fun _ _ => (smul_smul _ _ w).symm }⟩

lemma onePrice_pos {w} (h : S.ValidWidth w) : (onePrice w).Positive := by
  intro x hx n
  have p : 0 < x () := lt_of_le_of_ne (hx ()) (fun e => n (funext fun _ => e.symm))
  exact h.smul p

lemma principal_valid (S : Shape R) :
    (onePrice S.principal).Valid where
  nonempty := inferInstance
  valide p := onePrice_pos S.valid_principal p
  reaches := by
    have e : qr (fun j => principalWidth j.2) = S.principal :=
      funext fun j => Rat.cast_natCast _
    refine ⟨_,e.symm ▸ S.valid_principal, 1, ?_⟩
    rw [e]
    exact one_smul ℝ _

end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Aperture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler

/-! Rank lower bounds for graded samples. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}

/-- At width d>0, total credit allocated along a flag equals d
copies; the credit allocated between A and B is justified by
sample ranks, less one call premium. Here Y ⊇ Z can be taken
as the sample through B, resp. same with marks through A.
J the full sample, I the marks. -/
structure Credit (T : Tape P X) (D : Sb X → EReal) (π : Sb X → Prop) (d : ℤ) where
  tab : Sb X → ℝ
  bot : tab ⊥ = 0
  top : tab ⊤ = d * len C X
  earn {A B} (hab : A ≤ B) (ha : D A ≠ ⊥) (pa : π A) (pb : π B)
    {I J : Type} [Fintype I] [Fintype J] {s : J → P}
    (m : I → J) (ht : Function.Injective (red ∘ s ∘ m))
    {r : ℝ}
    (bound : ∀ Z, A ≤ Z → Z ≤ B →
      D Z ≤ D A + ↑(r+((Fintype.card I:ℝ)-d)*(rk Z-rk A) : ℝ))
    {X' : C} (p : Pack X X' J) {Y Z : Sb X'}
    (hy : ∀ y ∈ T.sample p s, (∀ j, p.proj j y ∈ B) → y ∈ Y)
    (hz : ∀ y ∈ Y, y ∈ Z → ∀ i, p.proj (m i) y ∈ A) :
    tab B - tab A ≤ gap Y Z + r



namespace Ribbon.OpenSky

variable [LengthComplete C] [Space C]
variable [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws] [Random.API]

variable {R : Ribbon X} {π : Sb X → Prop} {d : ℤ} {u : P}

def credit (h : R.OpenSky) (hs : R.Stable π) (hd : 0 < d) (u) :
    Credit (R.tape d u) R.deg π d where
  tab A := (R.cloud d u (fun _ => A)).mass
  bot := h.toAir.full.good.mass_bot (d,u)
  top := mass_top.trans (h.mass hd u)
  earn {A B} hab ha pa pb _ _ _ _ s m ht r bound _ p Y Z hy hz := by
    let T := R.cloud d u (fun _ => B)
    let f := T.scan p s
    have he (x) : f x ∈ Y := hy _ (Tape.sample_mono p s cloud_le ⟨x,rfl⟩)
      (fun j => by rw [Tape.proj_scan]; exact cloud_mem (T.read_mem x) _)
    have le : (T.cut (f.pull Z)).mass ≤ r + (R.cloud d u (fun _ => A)).mass := by
      refine h.capacity hs hd hab ha pa pb ht ((T.cut_le _).trans cloud_le)
        (fun _ h => cloud_mem (T.cut_le _ h)) ?_ bound
      intro w hw i
      obtain ⟨x,hx,rfl⟩ := Tape.mem_cut.mp hw
      exact (T.proj_scan p s x (m i)) ▸ hz _ (he x) hx i
    have hfy : f.push ⊤ ≤ Y := by rintro _ ⟨x,_,rfl⟩; exact he x
    refine le_trans ?_ (add_le_add_left (gap_mono_left hfy Z) r)

    change T.mass - _ ≤ _
    rw [Mor.gap_gc,gap,top_inf_eq,Sb.rk_top,← Tape.cut_mass]
    unfold Tape.mass at le ⊢
    linarith

end Ribbon.OpenSky


lemma Credit.reads {T : Tape P X} {D : Sb X → EReal} {π : Sb X → Prop} {d : ℤ}
    (h : Credit T D π d) (hm : T.mass = d * len C X)
    (hb : D ⊥ = 0) (hd : ∀ A, D A ≤ 0)
    (hi : π ⊥) (hj : π ⊤)
    {I : Type} [Fintype I] {s : I → P}
    (ht : Function.Injective (red ∘ s)) (hle : d ≤ Fintype.card I) :
    T.Reads s := by
  let p := Col.copies I X
  have e : T.mass ≤ rk (T.sample p s) := by
    rw [hm, ← h.top, ← sub_zero (h.tab ⊤), ← h.bot]
    refine le_trans (h.earn bot_le (by simp [hb]) hi hj id (s:=s) ht
      (r:=0) ?_ p (fun _ h _ => h) (Z:=⊥) ?_) (by simp [gap,Sb.rk_bot])
    · intro Z _ _
      apply (hd Z).trans
      rw [hb,zero_add,zero_add,Sb.rk_bot, sub_zero]
      exact EReal.coe_nonneg.mpr (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) ((len C).nonneg _))
    · simp +contextual
  have he : (T.scan p s).Monic :=
    (len_faithful C).monic_of_rk (((len C).rk_le_src _).antisymm e)
  rintro _ ⟨x,rfl⟩ hx
  rw [he (Tape.pack_ext p (x:=T.scan p s x) (y:=T.scan p s 0) (by simp [hx])), Tape.read_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

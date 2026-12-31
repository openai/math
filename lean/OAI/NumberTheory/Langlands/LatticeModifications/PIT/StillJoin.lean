module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Surge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stability under fee surcharges

An allowed mild coin can receive a second mild coin, in particular
that of a receipt. Order of payments as given, no interchange.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

section
variable {B : Bench} {X Y Z : B.N}

theorem Lamp.push_thin_le (p : Lamp B) {X Y : p.C} (f : Mor X Y) :
    f.push (p.thin X) ≤ p.thin Y := by
  have e : f ≫ₐ p.τ.app Y = p.τ.app X ≫ₐ f := p.τ.natural f
  rw [thin,thin,Mor.push_le_iff,← Mor.ker_seq,e]
  exact Mor.ker_le_seq ..

theorem Lamp.Good.short_seq {p : Lamp B} (h : p.Good) (f : B.Arr X Y) (g : B.Arr Y Z) :
    p.short f + p.short g ≤ p.short (f ≫ₐ g) + p.ν (p.eval Y) := by
  rw [h.short_thin,h.short_thin,h.short_thin,p.ν_thin,p.eye.map_seq,
    Mor.seq_push,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ p.pos.le
  let a := (p.eye.map f).push (p.thin (p.eval X))
  let b := p.thin (p.eval Y)
  let t := p.eye.map g
  let l := len p.C
  change l.sb a + l.sb (t.push b) ≤ l.sb (t.push a) + l.sb b
  have m : a ⊓ t.ker ≤ b ⊓ t.ker := inf_le_inf_right _ (p.push_thin_le _)
  linarith only [l.sb_mono m, l.sb_push_add t a, l.sb_push_add t b]

theorem Lamp.Good.damage_seq {p : Lamp B} (h : p.Good) (f : B.Arr X Y) (g : B.Arr Y Z) :
    p.damage (f ≫ₐ g) ≤ p.damage f + p.damage g := by
  simp only [damage,h.ν_ker,p.ν_coker]
  linarith only [h.short_seq f g]

end

variable {I : Type} {M : Machine I} {i : I}

theorem put_extra {A B C AB BC W}
    (e : CatWords A B AB) (d : CatWords AB C W)
    (e' : CatWords B C BC) (d' : CatWords A BC W)
    (f : EntryCoin M i B) (g : EntryCoin M i C) :
    put M i A BC W (f ≫ₐ put M i B C BC g) =
      put M i A B AB f ≫ₐ put M i AB C W g := by
  rw [put,(M.bench i).A.wl_seq,Mor.seq_assoc,← put_merge e d e' d' g]
  simp only [put, Mor.seq_assoc]

variable {s : Station I} {p : Lamps M}

theorem Mild.extra {R ε δ r : ℝ} {B C D : Tokens}
    (k : (p i).Good)
    (e : CatWords B C D) {f : EntryCoin M i B} {g : EntryCoin M i C}
    (u : Mild s p i R ε f) (v : Mild s p i (R+r) δ g)
    (b : Box s.F (s.K i) r B) :
    Mild s p i R (ε+δ) (f ≫ₐ put M i B C D g) := by
  intro A m a dis h
  have ab : CatWords A B (A ∪ B) := ⟨dis.mono_right e.left,rfl⟩
  have ad : CatWords A D (A ∪ D) := ⟨dis,rfl⟩
  have c : CatWords (A ∪ B) C (A ∪ D) :=
    deg_cat (by rw [← ab.add,add_assoc,e.add,ad.add])
  rw [put_extra ab c e ad]
  have bef := h.mono e.left (Finset.Subset.refl _)
  refine (div_le_div_of_nonneg_right (k.damage_seq _ _) ((s.s i).unit_pos _).le).trans ?_
  rw [add_div]
  apply add_le_add (u A m a ab.disj bef)
  rw [← c.eq]
  exact v _ m (a.union b ab.disj bef) c.disj (h.mono e.right (Finset.Subset.refl _))

theorem Still.extra {r : ℝ} {B C D : I → Tokens}
    (k : ∀ i, (p i).Good) (r0 : 0 ≤ r)
    (e : ∀ᶠ i in s.U.f, CatWords (B i) (C i) (D i))
    {f : Coins M B} {g : Coins M C}
    (u : Still s p f) (v : Still s p g)
    (b : ∀ᶠ i in s.U.f, Box s.F (s.K i) r (B i)) :
    Still s p (fun i => f i ≫ₐ put M i _ _ (D i) (g i)) := by
  intro R ε l d
  filter_upwards [u R _ l (half_pos d),v (R+r) _ (add_pos_of_pos_of_nonneg l r0)
    (half_pos d), e,b] with i u v e b
  exact (Mild.extra (k i) e u v b).mono le_rfl (add_halves _).le

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

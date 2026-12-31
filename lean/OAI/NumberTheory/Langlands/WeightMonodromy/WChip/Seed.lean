module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Auxiliary
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Restriction to scalars

At the seed sample (prime subfield), the scalar map is bijective.
Hence for profiles fitting already there, restriction identifies
each stack profile with a common scalar-cell profile. The latter
is also invariant under sliding by Frobenius steps.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open WeightMonodromy.MT EN
open scoped Ac

variable (p : ℕ) [Fact p.Prime]

private def base : ZMod p →+* Ball p 1 := ZMod.castHom (dvd_refl _) _

/-- The least sample. -/
public def seed : Sample p 1 := Sample.ofMap (base p)

public theorem seed_le (A : Sample p 1) : seed p ≤ A := by
  intro x hx
  obtain ⟨y, rfl⟩ := (Sample.mem_ofMap _ _).mp hx
  rw [A.mem_iff]
  let f : ZMod p →+* A := ZMod.castHom (dvd_refl _) _
  exact ⟨f y, DFunLike.congr_fun (Subsingleton.elim (A.embed.comp f) (base p)) y⟩

public section

theorem card_seed : Nat.card (seed p) = p := by
  change Nat.card (Set.range (base p)) = p
  rw [Nat.card_range_of_injective (base p).injective, Nat.card_eq_fintype_card, ZMod.card]

theorem width_seed : (seed p).width = Real.log p := by
  apply le_antisymm _ (seed p).log_le_width
  exact (seed p).width_le.trans (by rw [card_seed])

variable {p} {A C : Sample p 1} {l : ℕ}

theorem scalar_injective (A : Sample p 1) (l : ℕ) : Function.Injective (scalar A l) :=
  ZMod.castHom_injective _

theorem scalar_seed (p : ℕ) [Fact p.Prime] (l : ℕ) :
    Function.Bijective (scalar (seed p) l) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨scalar_injective .., ?_⟩
  rw [Stack.card, card_seed, Z, Nat.card_eq_fintype_card, ZMod.card]

theorem scalar_comp (q : Stack p l A →+* Stack p l C) :
    q.comp (scalar A l) = scalar C l :=
  Subsingleton.elim ..

variable [Env] {B : Bank} [B.Radial] {h : ℝ}

local notation "S" => B.geo.socket

theorem cast_restrict (q : Stack p l A →+* Stack p l C) :
    (S).castAt h q.toAddMonoidHom ≫ₐ restrict B A l h = restrict B C l h := by
  unfold restrict
  rw [← (S).castAt_comp]
  rw [← scalar_comp q]
  rfl

theorem monic_seed (B : Bank) [B.Radial] (p : ℕ) [Fact p.Prime] (l : ℕ) (h : ℝ) :
    (restrict B (seed p) l h).Monic :=
  B.geo.socket.cast_monic h _ (scalar_seed p l).2

variable {m : Mode} (O : Optic B p m) [O.Radial] {f g : Image}

/-- Common restriction of stack profiles at a fixed stage. -/
@[expose] def note (O : Optic B p m) (l : ℕ) (h : ℝ) (f : Image) :=
  (restrict B (seed p) l h).push (aux O (seed p) l h f)

theorem restrict_aux (A : Sample p 1)
    (hf : WFit m (seed p) l f) (ht : TopLE f (max 0 h)) :
    (restrict B A l h).push (aux O A l h f) = note O l h f := by
  rw [note, ← incl_aux O (seed_le p A) hf ht, ← Mor.seq_push, cast_restrict]

theorem monic_restrict_aux (A : Sample p 1)
    (hf : WFit m (seed p) l f) (ht : TopLE f (max 0 h)) :
    ((aux O A l h f).incl ≫ₐ restrict B A l h).Monic := by
  have hm := (monic_incl_aux O (seed_le p A) hf ht).seq (monic_seed B p l h)
  rwa [Mor.seq_assoc, cast_restrict] at hm

theorem note_slide (j : ℕ)
    (hf : WFit m (seed p) l f) (ht : TopLE f (max 0 h)) :
    note O l h (slide (j * Real.log p) f) = note O l h f := by
  rw [note, ← frob_aux O j hf ht, ← Mor.seq_push, cast_restrict]
  rfl

open Analysis.Langlands.Square MeasureTheory Arrows.Scene.Windows

theorem len_note (hf : WFit m (seed p) l f) (ht : TopLE f (max 0 h)) :
    (len (S).W.D).sb (note O l h f) = l * ∫ x, f x ∂rays := by
  rw [note, Length.sb_push_monic _ (monic_seed B p l h), len_aux O hf ht]

theorem note_zero (l : ℕ) (h : ℝ) : note O l h 0 = ⊥ := by
  rw [note, aux_zero, Mor.push_bot]

theorem note_mono (hf : WFit m (seed p) l f) (hg : WFit m (seed p) l g)
    (ht : TopLE g (max 0 h)) (e : f ≤ᵐ[rays] g) :
    note O l h f ≤ note O l h g :=
  Mor.push_mono _ (aux_mono O hf hg ht e)

theorem note_congr (h : ℝ) (hf : WFit m (seed p) l f) (e : f =ᵐ[rays] g) :
    note O l h f = note O l h g := by
  rw [note, note, aux_congr O h hf e]

theorem note_inf (hf : WFit m (seed p) l f) (hg : WFit m (seed p) l g)
    (hs : WFit m (seed p) l (f ⊔ g))
    (ht : TopLE f (max 0 h)) (ht' : TopLE g (max 0 h)) :
    note O l h (f ⊓ g) = note O l h f ⊓ note O l h g := by
  rw [note, note, note, aux_inf O hf hg hs ht ht', (monic_seed B p l h).push_inf]

theorem note_sup (hf : WFit m (seed p) l f) (hg : WFit m (seed p) l g)
    (hs : WFit m (seed p) l (f ⊔ g))
    (ht : TopLE f (max 0 h)) (ht' : TopLE g (max 0 h)) :
    note O l h (f ⊔ g) = note O l h f ⊔ note O l h g := by
  rw [note, note, note, aux_sup O hf hg hs ht ht', Mor.push_sup]

theorem drop_note {a b t} (st : Step a b t)
    (hf : WFit m (seed p) l f) (ht : TopLE f (max 0 a)) :
    (S).W.drop a b t (note O l a f) = note O l b (peel t f) := by
  rw [note, (S).W.drop_push st, drop_aux O st hf ht]
  rfl

end

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip

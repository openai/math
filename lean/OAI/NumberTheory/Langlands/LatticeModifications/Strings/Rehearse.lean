module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Stair
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Fuel
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.GoldRuns
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Rehearsing on the Forks

From proposed challenger tuples ("songs"), get one mixer per attempt,
with all auditions available on it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Dust Kiln Supply Palet Mirror
open scoped Ac

/-! ### Feeding an audition -/

section

variable {N : Ac.{0}} [Tensor N] {Y X Z E : N}
variable {w : Mor E (Y ⊗ₒ E)} {m : Mor E E}

theorem silent_zero : Silent m (0 : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) := by
  rw [Silent, Mor.seq_zero, Mor.zero_seq]

theorem silent_plug (h : RotorSet.Carries m w w) (f : Mor (X ⊗ₒ Y) Z) :
    Silent m (plug w f) := by
  unfold Silent plug
  rw [← Mor.seq_assoc, ← wl_seq, h]
  strings

private theorem plug_input (f : Mor (X ⊗ₒ Y) Z) :
    plug (m ≫ₐ w) f = X ◁ₐ m ≫ₐ plug w f := by
  simp [plug, wl_seq]

variable {r : ℕ+}

private theorem plug_sum (u : Fin r → Mor E (Y ⊗ₒ E)) (f : Mor (X ⊗ₒ Y) Z) :
    plug (∑ k, u k) f = ∑ k, plug (u k) f := by
  simp only [plug, tMap_sum, Mor.sum_seq]

variable {C : Ac.{0}} [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable {G : Gadget N C} {α : Type} [DecidableEq α] {J : Finset α}
variable {V W : Pair J → N} {R : Rack J E X V W} {i : Pair J}
variable {s : Stair G α X} {b : Shutter G α (W i)} {e : ℝ}

lemma Played.audition {x : Option (Fin r) → Spigot Y}
    {m : Masks r E} {g} (h : Played G.c x m g) {f : Mor (X ⊗ₒ Y) (W i)}
    (strike : ∀ l, Strike s b J i.j (key l) (plug (x l).val f) e)
    (lo : R.lo i = plug g (X ◁ₐ bip.fst ≫ₐ f))
    (hi : R.hi i = plug g (X ◁ₐ bip.snd ≫ₐ f))
    (quiet : ∀ k i', i'.j ≠ i.j → Quiet R (m.mask k) i') :
    Nonempty (Audition s R i b r e) := by
  obtain ⟨y,w,d⟩ := h
  refine ⟨⟨m, fun l => plug (y l) f, ?_, ?_, fun l => (strike l).cross (d l f), quiet⟩⟩
  · rw [lo, plug_proj, w.base]
  · rw [hi, plug_proj, w.row, plug_sum]
    exact Finset.sum_congr rfl (fun _ _ => plug_input _)

end

/-! ### One attempt -/

variable {A : Gear} {m : Mill A.N Badge} {F : Finset Badges} {t : Tuning}

/-- A tuple per grain, as challengers. -/
abbrev Songs {N : Ac.{0}} [Tensor N] (p : Book N Badge) (F : Finset Badges) (t : Tuning) :=
  ∀ j : F, Option (Fin (t.arity j)) → Spigot (p.v j)

abbrev Crowd {N : Ac.{0}} [Tensor N] (m : Mill N Badge) (F : Finset Badges) :=
  Mixer (fun j : F => m.double j)

structure Attempt (A : Gear) (m : Mill A.N Badge) {F : Finset Badges} {t : Tuning}
    (x : Songs m.b F t) (n : Crowd m F) : Prop where
  played (j : F) : ∃ ms, Played A.c (x j) ms (n.send j) ∧
    ∀ k j', j' ≠ j → RotorSet.Carries (ms.mask k) (n.send j') (n.send j')
  one : A.c.rank n.C = 1
  price {J : Finset Badges} {X : A.N} {V W : Pair J → A.N}
    {f : Fork J (fun j : F => m.double j) X V W} :
    f.Valid → ∀ H h, (f.rack n).price A.g H h ≤ (f.rack (duet m F)).price A.g H h

lemma attempt [BoardKit] [SemiRotorKit.{0,0}]
    {B : Badges} (onGear : A.On) (v : m.Valid B) (l : m.Light A.c.rank B)
    (sub : F ⊆ B.powerset) (ready : StringsReady A m t F)
    (x : Songs m.b F t) (weight : ∀ j k, A.c.rank (x j k).carrier = 1) :
    ∃ n, Attempt A m x n := by
  have hn := v.duos_runs l sub Subtype.val_injective Subtype.property
  choose w beat play using fun j : F =>
    (ready j j.prop).contest (wins onGear) (hn.single j) _ (weight j)
  have win := BoardKit.make_runs A.c.isRank A.c.unit_rank (fun j => (beat j).rank')
  refine ⟨_, ?_, win.one, fun h H u => h.price_le _ H u hn win beat⟩
  intro j
  obtain ⟨_,a⟩ := play j
  exact a.mixer (T := fun j : F => m.b.v j) win

/-! ### Ice and coal -/

variable {M : ℕ} {e : ℝ} {c : Cell Badge}
variable {x : Songs m.b c.G t} {n : Crowd m c.G}

def idx (i : Pair F) : F := ⟨i.j, i.mates.mem⟩

lemma Attempt.ice (h : Attempt A m x n)
    (bd : ∀ j ∈ c.G, (t.arity j : ℕ) ≤ M)
    {s : Stair A.g Badges (m.b.v c.A)}
    {a : Pair c.G → Band A.g (m.b.v c.A)}
    {b : ∀ i : Pair c.G, Shutter A.g Badges (m.b.v (c.A ∪ i.j))}
    (strike : ∀ i l, Strike s (b i) c.G i.j (key l)
      (plug (x (idx i) l).val (m.b.mul c.A i.j (c.A ∪ i.j))) e)
    (dummy : ∀ i, (a i).cut = (a i).base) (ep : 0 ≤ e) :
    Exam s ((iceFork m c).rack n) a b M e where
  pair i := by
    obtain ⟨_,p,q⟩ := h.played (idx i)
    refine ⟨_, bd _ i.mates.mem, p.audition (strike i) rfl rfl (fun k i' ne => ?_)⟩
    have g := q k (idx i') (fun eq => ne (congrArg Subtype.val eq))
    exact ⟨silent_plug g _, silent_plug g _, silent_zero⟩
  side i := side_zero (dummy i) ep

lemma Attempt.coal (h : Attempt A m x n)
    (bd : ∀ j ∈ c.G, (t.arity j : ℕ) ≤ M)
    (y : c.G)
    {s : Stair A.g Badges (m.b.v (c.A ∪ y.val))}
    {a : ∀ i : Pair (c.G.erase y.val), Band A.g (m.b.v (c.A ∪ i.j))}
    {b : ∀ i : Pair (c.G.erase y.val), Shutter A.g Badges (m.b.v (c.A ∪ y.val ∪ i.j))}
    (strike : ∀ i l, Strike s (b i) (c.G.erase y.val) i.j (key l)
      (plug (x (other y i) l).val (m.b.mul (c.A ∪ y.val) i.j (c.A ∪ y.val ∪ i.j))) e)
    (side : ∀ i, Kiln.Side (a i) (b i).toScreen
      (plug (x y none).val (m.b.mul (c.A ∪ i.j) y.val (c.A ∪ y.val ∪ i.j))) e) :
    Exam s ((coalFork m c y).rack n) a b M e where
  pair i := by
    obtain ⟨_,p,q⟩ := h.played (other y i)
    refine ⟨_, bd _ (other y i).prop, p.audition (strike i) rfl rfl (fun k i' ne => ?_)⟩
    have g := q k (other y i') (fun eq => ne (congrArg Subtype.val eq))
    exact ⟨silent_plug g _, silent_plug g _, silent_plug (q k y (other_ne y i).symm) _⟩
  side i := by
    obtain ⟨_,p,_⟩ := h.played y
    exact (side i).cross (p.base _)

end OAI.NumberTheory.Langlands.LatticeModifications.Strings

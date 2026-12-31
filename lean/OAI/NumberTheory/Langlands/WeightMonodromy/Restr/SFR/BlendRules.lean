module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Blend
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Calculus of invariant blends

Reindexings are isomorphisms. Thus horizontal (i.e., offset)
subobject calculations reduce to vertical ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {M : Type} {C T : Ac} [Abel C] [Measured C] [Abel T] [Measured T]

abbrev Rack.shift (X : Rack M C) (p : M → M) : Rack M C where
  get i := X (p i)
  bounded := X.bounded.imp fun _ h i => h (p i)

theorem Rack.exists_range (X : Rack M C) (S : X.Subs) :
    ∃ (Y : Rack M C) (f : Y.Arrows X (fun i => i)), ∀ i, (f i).range = S i :=
  let Y : Rack M C :=
    ⟨fun i => (S i).obj, X.bounded.imp fun _ h i => ((len C).sb_le _).trans (h i)⟩
  ⟨Y, fun i => (S i).incl, fun i => (S i).range_incl⟩

variable [AddGroup M]

theorem Offset.identity : Offset ((fun i => i) : M → M) := ⟨0, fun i => (add_zero i).symm⟩

theorem Offset.inverse {p : M → M} (hp : Offset p) :
    ∃ q, Offset q ∧ (fun i => p (q i)) = (fun i => i) := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨fun i => i + -a, ⟨-a, fun _ => rfl⟩,
    funext fun i => (ha _).trans (neg_add_cancel_right _ _)⟩

namespace Blend

variable (B : Blend M C T) (X Y Z : Rack M C) {p q : M → M}

theorem sub_eq {S U : X.Subs} (h : ∀ i, S i = U i) : B.sub X S = B.sub X U :=
  congrArg _ (funext h)

theorem sub_le : Monotone (B.sub X) := OrderHomClass.monotone _

theorem image_eq {f g} (h : ∀ i, f i = g i) : B.image X Y p f = B.image X Y p g :=
  congrArg _ (funext h)

theorem range_id (f) :
    (B.image X Y (fun i => i) f).range = B.sub Y (fun i => (f i).range) := by
  rw [← Mor.push_top, ← map_top (B.sub X), push_id]
  exact B.sub_eq _ fun i => Mor.push_top _

def reindex (p : M → M) : Mor (B.obj (X.shift p)) (B.obj X) :=
  B.image _ _ p fun _ => aid _

theorem reindex_seq (hp : Offset p) (hq : Offset q) :
    B.reindex (X.shift p) q ≫ₐ B.reindex X p = B.reindex X (fun i => p (q i)) := by
  unfold reindex
  rw [B.seq _ _ _ hq hp]
  exact B.image_eq _ _ fun i => Mor.seq_aid _

theorem reindex_split (hp : Offset p) :
    ∃ q, Offset q ∧ (B.reindex (X.shift p) q ≫ₐ B.reindex X p).IsIso := by
  obtain ⟨q, hq, h⟩ := hp.inverse
  refine ⟨q, hq, ?_⟩
  rw [B.reindex_seq _ hp hq]
  change (B.reindex X (fun i => p (q i))).IsIso
  rw [h, show B.reindex X (fun i => i) = aid _ from B.image_aid X]
  exact (IsoA.refl _).hom_isIso

theorem reindex_epic (hp : Offset p) : (B.reindex X p).Epic := by
  obtain ⟨_, _, e⟩ := B.reindex_split X hp
  exact e.epic.of_seq

theorem reindex_iso (hp : Offset p) : (B.reindex X p).IsIso := by
  obtain ⟨_, hq, e⟩ := B.reindex_split X hp
  exact e.of_seq_right (e.monic.of_seq.isIso (B.reindex_epic _ hq))

theorem factor (hp : Offset p) (f) :
    B.image X Y p f = B.image X (Y.shift p) (fun i => i) f ≫ₐ B.reindex Y p := by
  rw [reindex, B.seq _ _ _ .identity hp]
  exact B.image_eq _ _ fun _ => (Mor.seq_aid _).symm

theorem reindex_natural (hp : Offset p) (f) :
    B.reindex X p ≫ₐ B.image X Y (fun i => i) f =
      B.image (X.shift p) (Y.shift p) (fun i => i) (fun i => f (p i)) ≫ₐ B.reindex Y p := by
  unfold reindex
  rw [B.seq _ _ _ hp .identity, B.seq _ _ _ .identity hp]
  exact B.image_eq _ _ fun _ => (Mor.aid_seq _).trans (Mor.seq_aid _).symm

theorem reindex_push (hp : Offset p) (S : X.Subs) :
    (B.reindex X p).push (B.sub (X.shift p) fun i => S (p i)) = B.sub X S := by
  obtain ⟨Y, f, hf⟩ := X.exists_range S
  have : (fun i => (f i).range) = S := funext hf
  subst S
  rw [← B.range_id (Y.shift p) (X.shift p) (fun i => f (p i)),
    ← Mor.range_seq, ← B.reindex_natural _ _ hp, Mor.range_seq,
    (B.reindex_epic _ hp).range, Mor.push_top, range_id]

theorem push (hp : Offset p) (f : X.Arrows Y p) (S : X.Subs) (U : Y.Subs)
    (h : ∀ i, (f i).push (S i) = U (p i)) :
    (B.image X Y p f).push (B.sub X S) = B.sub Y U := by
  rw [B.factor _ _ hp, Mor.seq_push, push_id, ← B.reindex_push _ hp U]
  exact congrArg _ (B.sub_eq _ h)

theorem push_le (hp : Offset p) (f : X.Arrows Y p) (S : X.Subs) (U : Y.Subs)
    (h : ∀ i, (f i).push (S i) ≤ U (p i)) :
    (B.image X Y p f).push (B.sub X S) ≤ B.sub Y U := by
  rw [B.factor _ _ hp, Mor.seq_push, push_id, ← B.reindex_push _ hp U]
  exact Mor.push_mono _ (B.sub_le _ h)

theorem ker (hp : Offset p) (f) :
    (B.image X Y p f).ker = B.sub X (fun i => (f i).ker) := by
  rw [B.factor _ _ hp, Mor.ker_seq, (B.reindex_iso _ hp).monic.ker, Mor.pull_bot, ker_id]

theorem epic (hp : Offset p) (f : X.Arrows Y p) (h : ∀ i, (f i).Epic) :
    (B.image X Y p f).Epic := by
  rw [Mor.epic_iff_range, ← Mor.push_top, ← map_top (B.sub X), ← map_top (B.sub Y)]
  exact B.push _ _ hp _ _ _ fun i => (Mor.push_top _).trans (h i).range

theorem monic (hp : Offset p) (f : X.Arrows Y p) (h : ∀ i, (f i).Monic) :
    (B.image X Y p f).Monic := by
  rw [Mor.monic_iff_ker, B.ker _ _ hp, ← map_bot (B.sub X)]
  exact B.sub_eq _ fun i => (h i).ker

theorem short (f g) (h : ∀ i, ShortExactA (f i) (g i)) :
    ShortExactA (B.image X Y (fun i => i) f) (B.image Y Z (fun i => i) g) where
  monic := B.monic _ _ .identity _ fun i => (h i).monic
  epic := B.epic _ _ .identity _ fun i => (h i).epic
  exact := by
    rw [ExactA.iff_range, range_id, ker_id]
    exact B.sub_eq _ fun i => (h i).exact.range

theorem cap {S : X.Subs} {d} (h : ∀ i, (len C).sb (S i) ≤ d) :
    (len T).sb (B.sub X S) ≤ d := by
  have := B.compare X X S ⊥ d fun i => by simpa using h i
  simpa using this

theorem sb_const {S : X.Subs} {d} (h : ∀ i, (len C).sb (S i) = d) :
    (len T).sb (B.sub X S) = d := by
  refine le_antisymm (B.cap _ fun i => (h i).le) ?_
  have := B.compare X X ⊥ S (-d) fun i => by simp [h]
  simpa [← sub_eq_add_neg, sub_nonneg] using this

theorem len_const {d} (h : ∀ i, len C (X i) = d) : len T (B.obj X) = d := by
  have := B.sb_const X (S := ⊤) (d := d) fun i => by simpa using h i
  simpa using this

theorem sb_le {S : X.Subs} {U : Y.Subs} (h : ∀ i, (len C).sb (S i) ≤ (len C).sb (U i)) :
    (len T).sb (B.sub X S) ≤ (len T).sb (B.sub Y U) := by
  simpa using B.compare X Y S U 0 fun i => by simpa using h i

theorem sb_eq {S : X.Subs} {U : Y.Subs} (h : ∀ i, (len C).sb (S i) = (len C).sb (U i)) :
    (len T).sb (B.sub X S) = (len T).sb (B.sub Y U) :=
  le_antisymm (B.sb_le _ _ fun i => (h i).le) (B.sb_le _ _ fun i => (h i).ge)

end Blend
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

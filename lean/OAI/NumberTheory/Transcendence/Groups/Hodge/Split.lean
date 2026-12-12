module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Internal
import Mathlib.Data.Int.Interval

/-!
# Deligne splitting

The canonical direct sum which splits W and F for three opposed filtrations W, F, G.
It is exchanged with the one swapping F and G, modulo lower terms in **both** indices.

Here is the proof. In each weight bound W_n we exhibit a complementary space to F^p:
the "tail" from Deligne's formula. Using this we see that the Deligne summand for
`(p,q)`, `n = p+q`, complements

  W_{n-1} + (W_n ∩ F^{p+1}) in W_{n-1} + (W_n ∩ F^p).

Hence directness. We also get the spanning of W_n ∩ F^p by direct induction.
Now not only the tail but also the swapped tail is a sum of summands of the splitting;
these descriptions are helpful in comparing the splitting and its swap.

Treating G as independent of F works just as well as taking the conjugate of F.
We don't require finite-dimensionality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open DirectSum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W F G : ℤ → Submodule ℂ V}

section

lemma inf_le_delignePiece (W F G : ℤ → Submodule ℂ V) (i : ℤ × ℤ) :
    W (i.1 + i.2) ⊓ F i.1 ⊓ G i.2 ≤ delignePiece W F G i :=
  le_inf inf_le_left
    (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

lemma le_deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) :
    W n ⊓ G (n-p+1) ≤ deligneTail W G n p :=
  le_iSup₂_of_le n le_rfl le_rfl

lemma deligneTail_mono_left {m n} (hmn : m ≤ n) (p : ℤ) :
    deligneTail W G m p ≤ deligneTail W G n p :=
  iSup₂_le fun j hj => le_iSup₂_of_le j (le_trans hj hmn) le_rfl

lemma deligneTail_mono_right (hG : Antitone G) (n : ℤ) {p p'} (hp : p ≤ p') :
    deligneTail W G n p ≤ deligneTail W G n p' :=
  iSup₂_mono fun _ _ => inf_le_inf_left _ (hG (by omega))

lemma deligneTail_step (W G : ℤ → Submodule ℂ V) (n p : ℤ) :
    deligneTail W G n p = (W n ⊓ G (n-p+1)) ⊔ deligneTail W G (n-1) p := by
  refine le_antisymm (iSup₂_le fun j hj => ?_)
    (sup_le (le_deligneTail ..) (deligneTail_mono_left (by omega) p))
  rcases lt_or_eq_of_le hj with hj|rfl
  · exact le_sup_of_le_right (le_iSup₂_of_le j (by omega) le_rfl)
  · exact le_sup_left

lemma deligneTail_le_W (hW : Monotone W) (n p : ℤ) :
    deligneTail W G n p ≤ W n :=
  iSup₂_le fun _ hj => inf_le_left.trans (hW hj)

lemma delignePiece_def (W F G : ℤ → Submodule ℂ V) {n p q} (he : p + q = n) :
    delignePiece W F G (p,q) =
      (W n ⊓ F p) ⊓ ((W n ⊓ G q) ⊔ deligneTail W G n p) := by
  subst n; rfl

lemma delignePiece_le_tail (hG : Antitone G) (i : ℤ × ℤ) :
    delignePiece W F G i ≤ deligneTail W G (i.1 + i.2) (i.1+1) := by
  rcases i with ⟨p,q⟩
  rw [delignePiece_def _ _ _ rfl]
  apply inf_le_right.trans
  apply sup_le
  · exact (inf_le_inf_left _ (hG (by dsimp; omega))).trans (le_deligneTail ..)
  · exact deligneTail_mono_right hG _ (by dsimp; omega)

lemma delignePiece_def_pred (W F : ℤ → Submodule ℂ V) (hG : Antitone G)
    {n p q} (he : p + q = n) :
    delignePiece W F G (p,q) =
      (W n ⊓ F p) ⊓ ((W n ⊓ G q) ⊔ deligneTail W G (n-1) p) := by
  rw [delignePiece_def _ _ _ he, deligneTail_step, ← sup_assoc,
    sup_eq_left.mpr (inf_le_inf_left _ (hG (by omega)))]

end

namespace IsOpposed

variable (h : IsOpposed W F G)
include h

@[elab_as_elim]
lemma inductionW {motive : ℤ → Prop} (n : ℤ)
    (bot : ∀ n, W n = ⊥ → motive n)
    (step : ∀ n, motive (n-1) → motive n) : motive n := by
  obtain ⟨a, ha⟩ := h.botW
  rcases le_total n a with hn|hn
  · exact bot n (bot_unique ((h.monoW hn).trans ha.le))
  induction n, hn using Int.leInduction with
  | base => exact bot a ha
  | succ n _ ih => exact step _ (by simpa using ih)

@[elab_as_elim]
lemma inductionF {motive : ℤ → Prop} (p : ℤ)
    (bot : ∀ p, F p = ⊥ → motive p)
    (step : ∀ p, motive (p+1) → motive p) : motive p := by
  obtain ⟨a, ha⟩ := h.botF
  rcases le_total a p with hp|hp
  · exact bot p (bot_unique ((h.antiF hp).trans ha.le))
  induction p, hp using Int.leInductionDown with
  | base => exact bot a ha
  | pred p _ ih => exact step _ (by simpa using ih)

/-! ### Tail complement -/

/-- At weight n, terms in the Deligne formula lose their top piece upon
intersection with W_{n-1}. This applies equally to the tail (`q=n-p+1`)
and to the expression used in `delignePiece` (`q=n-p`). -/
lemma lower_tail {n p q} (he : n ≤ p + q) :
    W (n-1) ⊓ ((W n ⊓ G q) ⊔ deligneTail W G (n-1) p) =
      deligneTail W G (n-1) p := by
  rw [← inf_sup_assoc_of_le _ (deligneTail_le_W h.monoW _ _), sup_eq_right,
    ← inf_assoc, inf_of_le_left (h.monoW (by omega))]
  exact (inf_le_inf_left _ (h.antiG (by omega))).trans (le_deligneTail ..)

private lemma lower_of_opposition {n a p q} (he : n ≤ p + q) (ha : a + q = n + 1)
    {S : Submodule ℂ V} (hf : S ≤ W (n-1) ⊔ (W n ⊓ F a))
    (hg : S ≤ (W n ⊓ G q) ⊔ deligneTail W G (n-1) p) :
    S ≤ deligneTail W G (n-1) p := by
  have hg' : S ≤ W (n-1) ⊔ (W n ⊓ G q) :=
    hg.trans (sup_le le_sup_right
      (le_sup_of_le_left (deligneTail_le_W h.monoW _ _)))
  exact (le_inf ((le_inf hf hg').trans (h.disjoint _ _ _ ha)) hg).trans (h.lower_tail he).le

lemma disjoint_tail (n p : ℤ) :
    Disjoint (F p) (deligneTail W G n p) := by
  refine h.inductionW n ?_ ?_
  · intro n hn
    exact disjoint_bot_right.mono_right ((deligneTail_le_W h.monoW _ _).trans hn.le)
  intro n ih S hf ht
  have hf' : S ≤ W n ⊓ F p := le_inf (ht.trans (deligneTail_le_W h.monoW _ _)) hf
  rw [deligneTail_step] at ht
  exact ih hf (h.lower_of_opposition (by omega) (by omega) (le_sup_of_le_right hf') ht)

lemma sup_tail (n p : ℤ) :
    (W n ⊓ F p) ⊔ deligneTail W G n p = W n := by
  refine le_antisymm (sup_le inf_le_left (deligneTail_le_W h.monoW _ _)) ?_
  refine h.inductionW n (fun n hn => hn.le.trans bot_le) ?_
  intro n ih
  apply (h.spanning n p (n-p+1) (by omega)).trans
  refine sup_le (sup_le (ih.trans ?_) le_sup_left)
    (le_sup_of_le_right (le_deligneTail ..))
  exact sup_le_sup (inf_le_inf_right _ (h.monoW (by omega)))
    (deligneTail_mono_left (by omega) _)

/-! ### Splitting -/

lemma disjoint_piece {n p q} (he : p + q = n) :
    Disjoint (delignePiece W F G (p,q)) (W (n-1) ⊔ (W n ⊓ F (p+1))) := by
  rw [delignePiece_def_pred _ _ h.antiG he]
  intro S hs hf
  obtain ⟨hs, hg⟩ := le_inf_iff.mp hs
  exact h.disjoint_tail _ _ (hs.trans inf_le_right)
    (h.lower_of_opposition (by omega) (by omega) hf hg)

lemma independent_piece : iSupIndep (delignePiece W F G) := by
  apply iSupIndep_of_disjoint_lt (fun i => toLex (i.1 + i.2, -i.1))
  · rintro ⟨p,q⟩ ⟨p',q'⟩ he
    have he' := toLex.injective he
    simp only [Prod.mk.injEq] at he' ⊢
    omega
  rintro ⟨p,q⟩
  apply (h.disjoint_piece rfl).mono_right
  refine iSup₂_le fun j hj => ?_
  rw [Prod.Lex.lt_iff] at hj
  dsimp at hj
  rcases hj with hj|⟨hw,hp⟩
  · exact le_sup_of_le_left ((delignePiece_le_W ..).trans (h.monoW (by omega)))
  · exact le_sup_of_le_right (le_inf
      ((delignePiece_le_W ..).trans (h.monoW hw.le))
      ((delignePiece_le_F ..).trans (h.antiF (by omega))))

lemma span_piece {n p q} (he : p + q = n) :
    W n ⊓ F p ≤ delignePiece W F G (p,q) ⊔
      ((W (n-1) ⊓ F p) ⊔ (W n ⊓ F (p+1))) := by
  have hsub : (W (n-1) ⊓ F p) ⊔ (W n ⊓ F (p+1)) ≤ W n ⊓ F p :=
    sup_le (inf_le_inf_right _ (h.monoW (by omega)))
      (inf_le_inf_left _ (h.antiF (by omega)))
  rw [delignePiece_def_pred _ _ h.antiG he, inf_sup_assoc_of_le _ hsub]
  apply le_inf le_rfl
  apply inf_le_left.trans
  apply (h.spanning n (p+1) q (by omega)).trans
  conv => lhs; lhs; lhs; rw [← h.sup_tail _ p]
  exact (by ac_rfl : _ = _).le

lemma inf_eq_part (n p : ℤ) :
    W n ⊓ F p = part (delignePiece W F G) (fun i => i.1 + i.2 ≤ n ∧ p ≤ i.1) := by
  refine le_antisymm ?_ (part_le fun i hi =>
    le_inf ((delignePiece_le_W ..).trans (h.monoW hi.1))
      ((delignePiece_le_F ..).trans (h.antiF hi.2)))
  revert p
  refine h.inductionW n (fun n hn p => inf_le_left.trans (hn.le.trans bot_le)) ?_
  intro n ihn p
  refine h.inductionF p (fun p hp => inf_le_right.trans (hp.le.trans bot_le)) ?_
  intro p ihp
  apply (h.span_piece (q := n-p) (by omega)).trans
  exact sup_le (le_part _ _ (by dsimp; omega)) (sup_le
    ((ihn p).trans (part_mono _ fun _ hi => by omega))
    (ihp.trans (part_mono _ fun _ hi => by omega)))

lemma W_eq_part (n : ℤ) :
    W n = part (delignePiece W F G) (fun i => i.1 + i.2 ≤ n) := by
  refine le_antisymm ?_ (part_le fun i hi => (delignePiece_le_W ..).trans (h.monoW hi))
  obtain ⟨p,hp⟩ := h.topF
  apply le_trans (b := W n ⊓ F p) (by rw [hp, inf_top_eq])
  rw [h.inf_eq_part]
  exact part_mono _ fun _ => And.left

lemma F_eq_part (p : ℤ) :
    F p = part (delignePiece W F G) (fun i => p ≤ i.1) := by
  refine le_antisymm ?_ (part_le fun i hi => (delignePiece_le_F ..).trans (h.antiF hi))
  obtain ⟨n,hn⟩ := h.topW
  apply le_trans (b := W n ⊓ F p) (by rw [hn, top_inf_eq])
  rw [h.inf_eq_part]
  exact part_mono _ fun _ => And.right

lemma iSup_piece : ⨆ i, delignePiece W F G i = ⊤ := by
  obtain ⟨n, hn⟩ := h.topW
  apply top_unique
  rw [← hn, h.W_eq_part]
  exact part_le fun i _ => le_iSup _ i

/-- Deligne splitting theorem: direct sum. See `W_eq_part` and `F_eq_part`
for the filtrations it splits. -/
theorem internal : DirectSum.IsInternal (delignePiece W F G) :=
  isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.independent_piece h.iSup_piece

/-! ### The splitting and its swap -/

lemma tail_eq_part (n p : ℤ) :
    deligneTail W G n p =
      part (delignePiece W F G) (fun i => i.1 + i.2 ≤ n ∧ i.1 < p) := by
  let S := part (delignePiece W F G) (fun i => i.1 + i.2 ≤ n ∧ i.1 < p)
  have hs : S ≤ deligneTail W G n p :=
    part_le fun i hi =>
      (delignePiece_le_tail h.antiG _).trans
        ((deligneTail_mono_left hi.1 _).trans (deligneTail_mono_right h.antiG _ (by omega)))
  have hsp : deligneTail W G n p ≤ F p ⊔ S := by
    apply (deligneTail_le_W h.monoW _ _).trans
    unfold S
    rw [h.W_eq_part, h.F_eq_part, part_sup]
    exact part_mono _ fun _ hi => by omega
  rw [← inf_of_le_left hsp, ← inf_sup_assoc_of_le _ hs,
    (h.disjoint_tail n p).symm.eq_bot, bot_sup_eq]

lemma swap_tail_eq_part (n q : ℤ) :
    deligneTail W F n q =
      part (delignePiece W F G) (fun i => i.1 + i.2 ≤ n ∧ i.2 < q) := by
  simp only [deligneTail, h.inf_eq_part]
  exact le_antisymm
    (iSup₂_le fun n hn => part_mono _ fun i hi => by omega)
    (part_le fun i hi => le_iSup₂_of_le (i.1 + i.2) hi.1 (le_part _ i (by omega)))

lemma piece_sup_tail {n p q} (he : p + q = n) :
    delignePiece W F G (p,q) ⊔ deligneTail W G n p =
      (W n ⊓ G q) ⊔ deligneTail W G n p := by
  rw [delignePiece_def _ _ _ he, inf_comm (W n ⊓ F p),
    inf_sup_assoc_of_le _ le_sup_right, h.sup_tail,
    inf_of_le_left (sup_le inf_le_left (deligneTail_le_W h.monoW _ _))]

/-- Compared with the splitting with F and G swapped, error terms are
strictly lower in both indices. -/
theorem swap_piece_le (p q : ℤ) :
    delignePiece W G F (q,p) ≤ delignePiece W F G (p,q) ⊔
      part (delignePiece W F G) (fun i => i.1 < p ∧ i.2 < q) := by
  -- In the formula for the swapped piece, bound the left factor
  -- by adding a tail. Now both factors are sums of pieces.
  rw [delignePiece_def W G F (add_comm q p)]
  apply (inf_le_inf_right _ (le_sup_left (b := deligneTail W G (p+q) p))).trans
  rw [← h.piece_sup_tail rfl, h.tail_eq_part, h.inf_eq_part, h.swap_tail_eq_part,
    ← part_eq (delignePiece W F G) (p,q), part_sup, part_sup, part_sup, h.internal.part_inf]
  apply part_mono
  intro i hi
  rcases hi with ⟨hi|hi,hj⟩
  · exact .inl hi
  · right; omega

lemma swap_part_le (p : ℤ × ℤ → Prop)
    (hp : ∀ i j : ℤ × ℤ, j.1 < i.1 → j.2 < i.2 → p i → p j) :
    part (delignePiece W G F) (p ∘ Prod.swap) ≤ part (delignePiece W F G) p := by
  apply part_le
  rintro ⟨b,a⟩ hi
  exact (h.swap_piece_le a b).trans (sup_le (le_part _ (a,b) hi)
    (part_mono _ fun j hj => hp (a,b) j hj.1 hj.2 hi))

/-- Downsets for "strictly lower in both indices" determine the
same sum for the two splittings (after swapping indices). -/
lemma swap_part_eq (p : ℤ × ℤ → Prop)
    (hp : ∀ i j : ℤ × ℤ, j.1 < i.1 → j.2 < i.2 → p i → p j) :
    part (delignePiece W G F) (p ∘ Prod.swap) = part (delignePiece W F G) p :=
  le_antisymm (h.swap_part_le p hp)
    (h.swap.swap_part_le (p ∘ Prod.swap) fun _ _ h₁ h₂ => hp _ _ h₂ h₁)

lemma swap_piece_mod {n p q} (he : p + q = n) :
    delignePiece W G F (q,p) ≤ delignePiece W F G (p,q) ⊔ W (n-1) := by
  apply (h.swap_piece_le p q).trans
  rw [h.W_eq_part]
  exact sup_le_sup_left (part_mono _ fun _ hi => by omega) _

lemma swap_piece_sup {n p q} (he : p + q = n) :
    delignePiece W G F (q,p) ⊔ W (n-1) = delignePiece W F G (p,q) ⊔ W (n-1) :=
  le_antisymm (sup_le (h.swap_piece_mod he) le_sup_right)
    (sup_le (h.swap.swap_piece_mod (by omega)) le_sup_right)

lemma swap_proj_sub {n p q} (he : p + q = n) {x} (hx : x ∈ delignePiece W G F (q,p)) :
    x - h.internal.proj (p,q) x ∈ W (n-1) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (h.swap_piece_mod he hx)
  rw [h.W_eq_part] at hz ⊢
  rw [map_add, h.internal.proj_same hy,
    h.internal.mem_part.mp hz (p,q) (by dsimp; omega),
    add_zero, add_sub_cancel_left]
  exact hz

lemma swap_proj_proj {p q x} (hx : x ∈ delignePiece W G F (q,p)) :
    h.swap.internal.proj (q,p) (h.internal.proj (p,q) x) = x := by
  have hz := h.swap_proj_sub rfl hx
  rw [h.swap.W_eq_part] at hz
  have e := h.swap.internal.mem_part.mp hz (q,p) (by dsimp; omega)
  rwa [map_sub, h.swap.internal.proj_same hx, sub_eq_zero, eq_comm] at e

/-- Canonical piecewise isomorphism. -/
def swapEquiv (p q : ℤ) : delignePiece W G F (q,p) ≃ₗ[ℂ] delignePiece W F G (p,q) where
  toFun x := ⟨h.internal.proj _ x, h.internal.proj_mem ..⟩
  invFun x := ⟨h.swap.internal.proj _ x, h.swap.internal.proj_mem ..⟩
  left_inv x := Subtype.ext (h.swap_proj_proj x.prop)
  right_inv x := Subtype.ext (h.swap.swap_proj_proj x.prop)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

lemma swap_piece_eq_bot (p q : ℤ) :
    delignePiece W G F (q,p) = ⊥ ↔ delignePiece W F G (p,q) = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (h.swapEquiv p q).toEquiv.subsingleton_congr

lemma piece_fst_mem {a b} (ha : F a = ⊤) (hb : F b = ⊥)
    {i} (hi : delignePiece W F G i ≠ ⊥) : i.1 ∈ Set.Ico a b := by
  constructor
  · by_contra! hlt
    exact hi (bot_unique (h.disjoint_tail (i.1 + i.2) a
      (ha.symm ▸ le_top)
      ((delignePiece_le_tail h.antiG i).trans (deligneTail_mono_right h.antiG _ (by omega)))))
  · exact lt_of_not_ge fun hle => hi (bot_unique
      ((delignePiece_le_F ..).trans ((h.antiF hle).trans hb.le)))

lemma finite_piece : Set.Finite {i | delignePiece W F G i ≠ ⊥} := by
  obtain ⟨a,ha⟩ := h.topF
  obtain ⟨b,hb⟩ := h.botF
  obtain ⟨c,hc⟩ := h.topG
  obtain ⟨d,hd⟩ := h.botG
  apply ((Set.finite_Ico a b).prod (Set.finite_Ico c d)).subset
  rintro ⟨p,q⟩ hi
  exact ⟨h.piece_fst_mem ha hb hi,
    h.swap.piece_fst_mem hc hd (mt (h.swap_piece_eq_bot p q).mp hi)⟩

end IsOpposed

/-! ### Columns -/

lemma deligneColumn_eq (W F G : ℤ → Submodule ℂ V) :
    deligneColumn W F G =
      fun p => part (delignePiece W F G) (fun i => i.1 = p) := by
  funext p
  refine le_antisymm (iSup_le fun q => le_part _ _ rfl) (part_le ?_)
  rintro ⟨_,q⟩ rfl
  exact le_iSup_of_le q le_rfl

namespace IsOpposed

variable (h : IsOpposed W F G)
include h

lemma internal_column : DirectSum.IsInternal (deligneColumn W F G) := by
  rw [deligneColumn_eq]
  exact h.internal.coarsen Prod.fst

lemma F_eq_column (p : ℤ) :
    F p = part (deligneColumn W F G) (fun a => p ≤ a) := by
  rw [h.F_eq_part, deligneColumn_eq, part_fiber]

lemma column_sup (p : ℤ) :
    deligneColumn W F G p ⊔ F (p+1) = F p := by
  rw [h.F_eq_column, h.F_eq_column, ← part_eq (deligneColumn W F G) p, part_sup]
  exact le_antisymm (part_mono _ fun _ hi => by omega) (part_mono _ fun _ hi => by omega)

lemma column_disjoint (p : ℤ) :
    Disjoint (deligneColumn W F G p) (F (p+1)) := by
  rw [h.F_eq_column, ← part_eq (deligneColumn W F G) p]
  exact h.internal_column.part_disjoint fun _ _ _ => by omega

lemma column_eq_bot (p : ℤ) :
    deligneColumn W F G p = ⊥ ↔ F p = F (p+1) := by
  constructor
  · intro hx
    rw [← h.column_sup p, hx, bot_sup_eq]
  · intro he
    exact bot_unique (h.column_disjoint p le_rfl ((deligneColumn_le_F ..).trans he.le))

end IsOpposed

/-! ## Split criterion for opposition -/

/-- A (finite) bigrading splitting W and F. -/
structure BiSplits (W F : ℤ → Submodule ℂ V)
    (I : ℤ × ℤ → Submodule ℂ V) : Prop where
  internal : IsInternal I
  finite : Set.Finite {i | I i ≠ ⊥}
  eqW (n) : W n = part I (fun i => i.1 + i.2 ≤ n)
  eqF (p) : F p = part I (fun i => p ≤ i.1)

/-- Alignment: two splittings (with index conventions for F and G respectively)
agree modulo lower weights. -/
def BiAligned (W : ℤ → Submodule ℂ V) (I J : ℤ × ℤ → Submodule ℂ V) : Prop :=
  ∀ n p q : ℤ, p + q = n → I (p,q) ⊔ W (n-1) = J (q,p) ⊔ W (n-1)

lemma IsOpposed.biSplits (h : IsOpposed W F G) :
    BiSplits W F (delignePiece W F G) :=
  ⟨h.internal, h.finite_piece, h.W_eq_part, h.F_eq_part⟩

lemma IsOpposed.biAligned (h : IsOpposed W F G) :
    BiAligned W (delignePiece W F G) (delignePiece W G F) :=
  fun _ _ _ he => (h.swap_piece_sup he).symm

variable {I J : ℤ × ℤ → Submodule ℂ V}

lemma BiAligned.symm (h : BiAligned W I J) : BiAligned W J I :=
  fun _ _ _ he => (h _ _ _ ((add_comm ..).trans he)).symm

lemma BiAligned.le (h : BiAligned W I J) {n p q} (he : p + q = n) :
    I (p,q) ≤ J (q,p) ⊔ W (n-1) :=
  le_sup_left.trans (h _ _ _ he).le

lemma BiAligned.of_le
    (h : ∀ n p q : ℤ, p + q = n → I (p,q) ≤ J (q,p) ⊔ W (n-1))
    (h' : ∀ n p q : ℤ, p + q = n → J (p,q) ≤ I (q,p) ⊔ W (n-1)) :
    BiAligned W I J := fun _ _ _ he =>
  le_antisymm (sup_le (h _ _ _ he) le_sup_right)
    (sup_le (h' _ _ _ ((add_comm ..).trans he)) le_sup_right)

namespace BiSplits

variable (h : BiSplits W F I)
include h

lemma monoW : Monotone W := by
  intro m n hmn
  rw [h.eqW, h.eqW]
  exact part_mono _ fun _ hi => le_trans hi hmn

lemma antiF : Antitone F := by
  intro p q hpq
  rw [h.eqF, h.eqF]
  exact part_mono _ fun _ hi => hpq.trans hi

lemma le_W (i : ℤ × ℤ) : I i ≤ W (i.1 + i.2) := by
  rw [h.eqW]
  exact le_part _ i le_rfl

lemma le_F (i : ℤ × ℤ) : I i ≤ F i.1 := by
  rw [h.eqF]
  exact le_part _ i le_rfl

lemma eq_inf (n p) :
    W n ⊓ F p = part I (fun i => i.1 + i.2 ≤ n ∧ p ≤ i.1) := by
  rw [h.eqW, h.eqF, h.internal.part_inf]

lemma part_eq_top {P} (hp : ∀ i, I i ≠ ⊥ → P i) : part I P = ⊤ := by
  apply top_unique
  rw [← h.internal.submodule_iSup_eq_top]
  refine iSup_le fun i => ?_
  by_cases hi : I i = ⊥
  · exact hi.le.trans bot_le
  exact le_part _ i (hp i hi)

lemma topW : ∃ n, W n = ⊤ := by
  obtain ⟨n, hn⟩ := (h.finite.image fun i => i.1 + i.2).bddAbove
  exact ⟨n, (h.eqW _).trans (h.part_eq_top fun i hi => hn ⟨i,hi,rfl⟩)⟩

lemma topF : ∃ p, F p = ⊤ := by
  obtain ⟨p, hp⟩ := (h.finite.image Prod.fst).bddBelow
  exact ⟨p, (h.eqF _).trans (h.part_eq_top fun i hi => hp ⟨i,hi,rfl⟩)⟩

lemma botW : ∃ n, W n = ⊥ := by
  obtain ⟨n, hn⟩ := (h.finite.image fun i => i.1 + i.2).bddBelow
  refine ⟨n-1, (h.eqW _).trans (bot_unique (part_le fun i hi => ?_))⟩
  suffices I i = ⊥ from this.le
  by_contra hne
  have : n ≤ i.1 + i.2 := hn ⟨i,hne,rfl⟩
  omega

lemma botF : ∃ p, F p = ⊥ := by
  obtain ⟨p, hp⟩ := (h.finite.image Prod.fst).bddAbove
  refine ⟨p+1, (h.eqF _).trans (bot_unique (part_le fun i hi => ?_))⟩
  suffices I i = ⊥ from this.le
  by_contra hne
  have : i.1 ≤ p := hp ⟨i,hne,rfl⟩
  omega

lemma part_aligned_le (ha : BiAligned W I J) (P : ℤ × ℤ → Prop)
    (hp : ∀ i j : ℤ × ℤ, j.1 + j.2 < i.1 + i.2 → P i → P j) :
    part J (P ∘ Prod.swap) ≤ part I P := by
  apply part_le
  rintro ⟨q,p⟩ hi
  apply (ha.symm.le rfl).trans
  rw [h.eqW]
  exact sup_le (le_part _ (p,q) hi) (part_mono _ fun j hj =>
    hp (p,q) j (by dsimp; omega) hi)

lemma part_aligned (h' : BiSplits W G J) (ha : BiAligned W I J) (P : ℤ × ℤ → Prop)
    (hp : ∀ i j : ℤ × ℤ, j.1 + j.2 < i.1 + i.2 → P i → P j) :
    part J (P ∘ Prod.swap) = part I P :=
  le_antisymm (h.part_aligned_le ha P hp)
    (h'.part_aligned_le ha.symm (P ∘ Prod.swap) fun i j hij =>
      hp i.swap j.swap (by dsimp; omega))

lemma aligned_slice (h' : BiSplits W G J) (ha : BiAligned W I J) (n q) :
    W (n-1) ⊔ (W n ⊓ G q) =
    part I (fun i => i.1 + i.2 < n ∨ (i.1 + i.2 = n ∧ q ≤ i.2)) := by
  rw [h'.eq_inf, h'.eqW, part_sup, ← h.part_aligned h' ha _ (by intros; omega)]
  congr 1
  funext i
  dsimp
  apply propext
  omega

/-- Opposed if the splittings agree in the graded. -/
theorem opposed (h' : BiSplits W G J) (ha : BiAligned W I J) :
    IsOpposed W F G where
  monoW := h.monoW
  antiF := h.antiF
  antiG := h'.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botF
  topF := h.topF
  botG := h'.botF
  topG := h'.topF
  disjoint n p q he := by
    rw [h.aligned_slice h' ha, h.eq_inf, h.eqW, part_sup, h.internal.part_inf]
    exact part_mono _ fun i hi => by omega
  spanning n p q he := by
    rw [sup_right_comm, h.aligned_slice h' ha, h.eq_inf, h.eqW, part_sup]
    exact part_mono _ fun i hi => by omega

end BiSplits

namespace IsOpposed

variable (h : IsOpposed W F G)
include h

lemma eq_delignePiece (hspan : ⨆ i, I i = ⊤)
    (hle : ∀ i, I i ≤ delignePiece W F G i) :
    I = delignePiece W F G :=
  (h.independent_piece.le_iff_eq_of_iSup_eq_top hspan).mp hle

/-- Uniqueness via the "lower in both indices" rule. It even suffices that `I` spans,
`I` is bounded by the right W,F steps, `J` is bounded by the right W,G steps, and
there is triangularity in the specified direction. -/
theorem unique
    (hspan : ⨆ i, I i = ⊤)
    (hI : ∀ i, I i ≤ W (i.1 + i.2) ⊓ F i.1)
    (hJ : ∀ i, J i ≤ W (i.1 + i.2) ⊓ G i.1)
    (hIJ : ∀ p q, I (p,q) ≤ J (q,p) ⊔ part J (fun i => i.1 < q ∧ i.2 < p)) :
    I = delignePiece W F G := by
  apply h.eq_delignePiece hspan
  rintro ⟨p,q⟩
  rw [delignePiece_def _ _ _ rfl]
  apply le_inf (hI _)
  apply (hIJ p q).trans
  apply sup_le_sup
  · rw [add_comm p q]; exact hJ _
  · apply part_le
    intro i hi
    apply (hJ i).trans
    exact le_iSup₂_of_le (i.1 + i.2) (by omega)
      (inf_le_inf_left _ (h.antiG (by omega)))

/-- An often useful special case in which one can check a splitting. -/
lemma eq_delignePiece_of_split
    (hspan : ⨆ i, I i = ⊤)
    (hI : ∀ i, I i ≤ W (i.1 + i.2) ⊓ F i.1 ⊓ G i.2) :
    I = delignePiece W F G :=
  h.eq_delignePiece hspan fun i => (hI i).trans (inf_le_delignePiece ..)

end IsOpposed

end OAI.NumberTheory.Transcendence.Groups

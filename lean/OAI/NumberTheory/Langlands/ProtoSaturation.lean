module

public import OAI.NumberTheory.Langlands.ProtoAdd.Integral
public import OAI.NumberTheory.Langlands.ProtoAdd.Seg
public import OAI.NumberTheory.Langlands.Sq.SqSquare
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Saturated subquotient relations

These are composable; they induce degree subtraction on intervals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open bip

variable {G : Ac} {X Y Z W : G}

namespace bip

def shuffling : Mor (bip (bip X Y) (bip Z W)) (bip (bip X Z) (bip Y W)) :=
  lift (lift (fst ≫ₐ fst) (snd ≫ₐ fst)) (lift (fst ≫ₐ snd) (snd ≫ₐ snd))

theorem shuffling_invol :
    shuffling ≫ₐ shuffling = aid (bip (bip X Y) (bip Z W)) := by
  apply ext_in <;> apply ext_in <;> simp [shuffling]

/-- Interchange of summands. -/
def bipShuffle (X Y Z W : G) : IsoA (bip (bip X Y) (bip Z W)) (bip (bip X Z) (bip Y W)) :=
  ⟨shuffling, shuffling, shuffling_invol, shuffling_invol⟩

end bip

variable [Abel G]

namespace Sq

variable (q : Sq X Y)

theorem shuffle_prod_rel (r : Sq Z W) :
    (bipShuffle X Y Z W).hom.push (q.rel.prod r.rel) = (q.prod r).rel := by
  rw [IsoA.push_eq_pull]
  ext p
  simp [bipShuffle, shuffling]

theorem fst_push_rel : fst.push q.rel = q.hi := by
  rw [hi, pull, Mor.pull_top, top_inf_eq]

theorem snd_push_rel : snd.push q.rel = ⊤ := by
  simpa [Sq.push] using q.push_top

theorem inr_pull_rel : inr.pull q.rel = ⊥ :=
  bot_unique fun _ h => q.uniq (by simpa using h) q.has_zero

theorem inl_pull_rel : inl.pull q.rel = q.lo := Sb.ext fun _ => by simp [mem_lo]

theorem rel_inf_pull (V : Sb Y) :
    q.rel ⊓ fst.pull (q.pull V) = q.rel ⊓ snd.pull V := by
  ext p
  simp only [Sb.mem_inf, Sq.mem_rel, Mor.mem_pull]
  exact and_congr_right fun h => q.mem_pull_iff h V

end Sq

namespace ProtoAdd

variable (P : ProtoAdd G) (x : P.Sym X) (y : P.Sym Y) (z : P.Sym Z) (w : P.Sym W)

theorem intg_shuffling :
    P.Intg (P.plus (P.plus x y) (P.plus z w))
      (P.plus (P.plus x z) (P.plus y w)) shuffling :=
  (((P.intg_fst x y).fst_seq _).lift ((P.intg_fst z w).snd_seq _)).lift
    (((P.intg_snd x y).fst_seq _).lift ((P.intg_snd z w).snd_seq _))

theorem respects_shuffle :
    P.Respects (P.plus (P.plus x y) (P.plus z w))
      (P.plus (P.plus x z) (P.plus y w)) (bipShuffle X Y Z W) :=
  ⟨P.intg_shuffling .., P.intg_shuffling ..⟩

theorem d_prod_rel (q : Sq X Y) (r : Sq Z W) :
    P.d (P.plus (P.plus x z) (P.plus y w)) (q.prod r).rel =
      P.d (P.plus x y) q.rel + P.d (P.plus z w) r.rel := by
  rw [← q.shuffle_prod_rel, (P.respects_shuffle x y z w).d, d_plus]

theorem d_rel_le_hi (q : Sq X Y) :
    P.d (P.plus x y) q.rel ≤ P.d x q.hi := by
  simpa [q.fst_push_rel, q.inr_pull_rel] using P.bound_left x y q.rel

theorem d_rel_le_lo (q : Sq X Y) :
    P.d (P.plus x y) q.rel ≤ P.d x q.lo + P.d y ⊤ := by
  rw [add_comm]
  simpa [q.snd_push_rel, q.inl_pull_rel] using P.bound_right x y q.rel

theorem sat_epi {f : Mor X Y} (hf : f.Epic) :
    P.Sat x y (Sq.epi f hf) ↔ P.Strict x y f := by
  constructor
  · intro h
    have hl := h.left
    rw [Sq.epi_hi] at hl
    refine ⟨hl.ge, ?_⟩
    rw [hf.range, ← hl, h.right, Sq.epi_lo, add_comm]
  · intro h
    have he : P.d (P.plus x y) (Sq.epi f hf).rel = P.d x ⊤ := h.intg.graph
    exact ⟨h.intg.rat, by rw [he, Sq.epi_hi],
      by rw [he, h.total, hf.range, Sq.epi_lo, add_comm]⟩

theorem sat_iso (e : IsoA X Y) :
    P.Sat x y (Sq.epi e.hom e.hom_epic) ↔ P.Respects x y e :=
  (P.sat_epi _ _ _).trans ⟨Strict.respects, Respects.strict⟩

theorem sat_refl : P.Sat x x (Sq.refl X) :=
  (P.sat_iso _ _ _).mpr (P.respects_refl x)

theorem sat_mono {i : Mor X Y} (hi : i.Monic) :
    P.Sat y x (Sq.mono i hi) ↔ P.Strict x y i := by
  have he : (Sq.mono i hi).rel = (swap X Y).hom.push i.graph := by
    rw [IsoA.push_eq_pull]
    ext p; simp [swap]
  constructor
  · intro h
    have hl := h.left
    rw [he, d_swap, Sq.mono_hi] at hl
    have hr := h.right
    rw [he, d_swap, Sq.mono_lo, d_bot, zero_add] at hr
    exact ⟨hr.ge, by rw [hi.ker, d_bot, add_zero, ← hl, hr]⟩
  · intro h
    constructor
    · rw [he, d_swap]; exact h.intg.rat
    · rw [he, d_swap, h.intg.graph, h.total, hi.ker, d_bot, add_zero, Sq.mono_hi]
    · rw [he, d_swap, h.intg.graph, Sq.mono_lo, d_bot, zero_add]

variable {P x y z w} {q : Sq X Y}

theorem Sat.hi (h : P.Sat x y q) : P.d x q.hi ≠ ⊥ :=
  h.left.symm.trans_ne h.rat

theorem Sat.lo (h : P.Sat x y q) : P.d x q.lo ≠ ⊥ :=
  (EReal.add_ne_bot_iff.mp (h.right.symm.trans_ne h.rat)).1

theorem Sat.total (h : P.Sat x y q) :
    P.d x q.hi = P.d x q.lo + P.d y ⊤ :=
  h.left.symm.trans h.right

theorem Sat.pull (h : P.Sat x y q) (V : Sb Y) :
    P.d x (q.pull V) = P.d x q.lo + P.d y V := by
  have hl := P.restrict_left x y h.rat
    (by rw [q.fst_push_rel, q.inr_pull_rel, d_bot, add_zero, h.left])
    ((q.pull_le_hi V).trans_eq q.fst_push_rel.symm)
  have hr := P.restrict_right x y h.rat
    (by rw [q.snd_push_rel, q.inl_pull_rel, h.right, add_comm])
    ((le_top (a := V)).trans_eq q.snd_push_rel.symm)
  rw [q.inr_pull_rel, d_bot, add_zero, q.rel_inf_pull] at hl
  rw [← hl, hr, q.inl_pull_rel, add_comm]

theorem Sat.push (h : P.Sat x y q) {U : Sb X} (hl : q.lo ≤ U) (hu : U ≤ q.hi) :
    P.d x U = P.d x q.lo + P.d y (q.push U) := by
  rw [← h.pull, q.pull_push_of_mem hl hu]

theorem Sat.prod {r : Sq Z W} (h : P.Sat x y q) (k : P.Sat z w r) :
    P.Sat (P.plus x z) (P.plus y w) (q.prod r) where
  rat := by rw [d_prod_rel]; exact EReal.add_ne_bot_iff.mpr ⟨h.rat, k.rat⟩
  left := by rw [d_prod_rel, Sq.prod_hi, d_plus, h.left, k.left]
  right := by rw [d_prod_rel, Sq.prod_lo, d_plus, h.right, k.right, d_plus_top,
    add_add_add_comm]

theorem Sat.d_seq_rel (h : P.Sat x y q) (z : P.Sym Z) (r : Sq Y Z) :
    P.d (P.plus x z) (q.seq r).rel = P.d x q.lo + P.d (P.plus y z) r.rel := by
  have he := (h.prod (P.sat_refl z)).pull r.rel
  rw [Sq.prod_lo, d_plus, Sq.refl_lo, d_bot, add_zero] at he
  exact he

theorem sat_iff :
    P.Sat x y q ↔ P.d (P.plus x y) q.rel ≠ ⊥ ∧
      P.d (P.plus x y) q.rel = P.d x q.hi ∧
      P.d (P.plus x y) q.rel = P.d x q.lo + P.d y ⊤ :=
  ⟨fun h => ⟨h.rat, h.left, h.right⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem Sat.seq_iff {r : Sq Y Z} (h : P.Sat x y q) :
    P.Sat x z (q.seq r) ↔ P.Sat y z r := by
  have c := P.cancellable x h.lo
  rw [sat_iff, sat_iff, h.d_seq_rel, Sq.seq_lo, Sq.seq_hi, h.pull, h.pull,
    add_assoc, c.inj_right, c.inj_right, EReal.add_ne_bot_iff, and_iff_right h.lo]

theorem Sat.seq {r : Sq Y Z} (h : P.Sat x y q) (k : P.Sat y z r) :
    P.Sat x z (q.seq r) :=
  h.seq_iff.mpr k

theorem Intg.respects_shear {f : Mor X Z} (hf : P.Intg x z f) :
    P.Respects (P.plus x z) (P.plus x z) (shear f) :=
  ⟨(P.intg_fst x z).lift ((P.intg_snd x z).add (hf.fst_seq z)),
    (P.intg_fst x z).lift ((P.intg_snd x z).add (hf.neg.fst_seq z))⟩

theorem Intg.pull_rel {r : Sq Z W} {f : Mor X Z} (hf : P.Intg x z f)
    {U : Sb (bip Y W)}
    (h : ∀ ⦃a b c⦄, q.has a b → pair b c ∈ U → r.has (f a) c) :
    P.d (P.plus x z) ((q.prod r).pull U) =
      P.d x (q.pull (fst.push U)) + P.d z r.lo := by
  rw [← d_plus, ← hf.respects_shear.d ((q.pull _).prod _)]
  congr 1
  rw [IsoA.push_eq_pull]
  ext v
  simp only [Sq.mem_pull, Sq.prod_has, Mor.mem_pull, Sb.mem_prod, shear, lift_apply,
    Mor.add_apply, Mor.seq_apply, Mor.neg_apply, fst_pair, snd_pair, r.mem_lo,
    ← sub_eq_add_neg]
  constructor
  · rintro ⟨p, hp, hq, hr⟩
    exact ⟨⟨_, ⟨p, hp, rfl⟩, hq⟩,
      by simpa using r.has_sub hr (h (c := snd.act p) hq (by rwa [pair_eta]))⟩
  · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hq⟩, hr⟩
    exact ⟨p, hp, hq,
      by simpa using r.has_add hr (h (c := snd.act p) hq (by rwa [pair_eta]))⟩

theorem Intg.pull_graph {r : Sq Z W} {f : Mor X Z} (hf : P.Intg x z f)
    {g : Mor Y W} (h : q.Square r f g) :
    P.d (P.plus x z) ((q.prod r).pull g.graph) = P.d x q.hi + P.d z r.lo := by
  rw [hf.pull_rel, fst_push_graph, Sq.pull_top]
  intro a b c hq hg
  have : g b = c := by simpa using hg
  rw [← this]; exact h hq

theorem Sat.descend {r : Sq Z W} (h : P.Sat x y q) (k : P.Sat z w r)
    {f : Mor X Z} {g : Mor Y W} (e : q.Square r f g) (hf : P.Intg x z f) :
    P.Intg y w g := by
  have he := hf.pull_graph e
  rw [(h.prod k).pull, Sq.prod_lo, d_plus, h.total,
    add_right_comm _ (P.d y _), ((P.cancellable x h.lo).add (P.cancellable z k.lo)).inj_right]
    at he
  exact he.ge

theorem Sat.unique {z : P.Sym Y} (h : P.Sat x y q) (k : P.Sat x z q) :
    P.Respects y z (IsoA.refl Y) :=
  ⟨h.descend k q.square_aid (P.intg_aid x), k.descend h q.square_aid (P.intg_aid x)⟩

namespace Strict

/-- Descend across a strict epimorphism. -/
theorem desc {f : Mor X Y} (h : P.Strict x y f) (hf : f.Epic)
    {g : Mor Y Z} (hg : P.Intg x z (f ≫ₐ g)) : P.Intg y z g := by
  refine ((P.sat_epi _ _ hf).mpr h).descend (P.sat_refl z) ?_ hg
  intro a b he
  simp [Sq.epi_has.mp he]

/-- Lift through a strict monomorphism. -/
theorem lift {f : Mor X Y} (h : P.Strict x y f) (hf : f.Monic)
    {g : Mor Z X} (hg : P.Intg z y (g ≫ₐ f)) : P.Intg z x g := by
  refine (P.sat_refl z).descend ((P.sat_mono _ _ hf).mpr h) ?_ hg
  intro a b he
  simp [Sq.refl_has.mp he]

theorem map {f : Mor X Y} {g : Mor Z W}
    (h : P.Strict x y f) (k : P.Strict z w g) :
    P.Strict (P.plus x z) (P.plus y w) (map f g) where
  intg := h.intg.map k.intg
  total := by rw [ker_map, range_map, d_plus_top, d_plus, d_plus, h.total, k.total,
    add_add_add_comm]

theorem seq_epi {f : Mor X Y} {g : Mor Y Z}
    (h : P.Strict x y f) (k : P.Strict y z g) (hf : f.Epic) :
    P.Strict x z (f ≫ₐ g) where
  intg := h.intg.seq k.intg
  total := by rw [Mor.range_seq, Mor.ker_seq, h.pull_all hf, h.total, hf.range,
    Mor.push_top, k.total, add_assoc]

theorem seq_mono {f : Mor X Y} {g : Mor Y Z}
    (h : P.Strict x y f) (k : P.Strict y z g) (hg : g.Monic) :
    P.Strict x z (f ≫ₐ g) where
  intg := h.intg.seq k.intg
  total := by rw [Mor.range_seq, Mor.ker_seq, k.push_all hg, hg.ker, Mor.pull_bot, h.total]

end Strict
end ProtoAdd
end OAI.NumberTheory.Langlands

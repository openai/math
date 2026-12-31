module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.Spring
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.PostClock
public import OAI.NumberTheory.Langlands.EN.Patchbay.Deliver
import OAI.ArithmeticGeometry.Langlands.Codec.Carries

/-!
# Return mail

The exchange stamps are mutual inverses, compatible with global
scalars, modulo small errors. Also, residue characteristics are
units.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

open ArithmeticGeometry.Langlands SetTheory.Langlands

open Filter NumberField

variable (r : Run) (M : ℕ → Type) {b c : Bool}

theorem return_small (h : b ≠ c) :
    ((- r.kit.t c b).mul (- r.kit.t (A := M) b c) - 1).Small := by
  have he : ∃ T, ∀ i, r.c.vol (r.t i) b ≤ T * r.c.vol (r.t i) c := by
    cases b <;> cases c
    · contradiction
    · exact ⟨1, fun i => by rw [one_mul]; exact (r.c.balance _).1⟩
    · exact ⟨_, fun i => (r.c.balance _).2.trans_eq (mul_comm ..)⟩
    · contradiction
  obtain ⟨T, hT⟩ := he
  refine ⟨_, Eventually.of_forall fun i m =>
    ((r.P.sheet b).codec.few_move_move (r.P.sheet c).codec (hT i)).congr fun x => ?_⟩
  rw [Post.sub_apply, Post.mul_apply, Post.neg_apply, Post.neg_apply,
    r.kit.t_apply h, r.kit.t_apply h.symm, neg_neg, neg_neg, Post.one_apply]

theorem return_intertwine (h : b ≠ c) (x : 𝓞 r.P.E) :
    ((r.kit.t (A := M) b c).mul (r.kit.coef b (fun _ _ => (r.P.sheet b).codec.int x)) -
      (r.kit.coef c (fun _ _ => (r.P.sheet c).codec.int x)).mul (r.kit.t b c)).Small := by
  refine ⟨_, Eventually.of_forall fun i m =>
    ((r.P.sheet c).codec.few_move_mul (r.P.sheet b).codec (r.height i b)
      (a := fun _ => x) (fun _ => le_rfl) id).congr fun y => ?_⟩
  rw [Post.sub_apply, Post.mul_apply, Post.mul_apply, r.kit.t_apply h,
    r.kit.t_apply h, Kit.coef_apply, Kit.coef_apply, mul_neg, neg_sub_neg]
  rfl

private theorem divmod (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] :
    ∃ (f : integers K → integers K) (m n : ℕ), FewAdd m f ∧
      Few n (fun x => (resChar K).val • f x - x) := by
  let p := (resChar K).val
  have hd (x : integers K) : ∃ y, p • y - x = -(Word.mk 1 x).out := by
    have h := Word.mk_eq_iff_dvd.mp (Word.mk_out (Word.mk 1 x)).symm
    rw [pow_one] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by rw [nsmul_eq_mul, ← hy]; abel⟩
  choose f hf using hd
  obtain ⟨n, hn⟩ : ∃ n, Few n (fun x => p • f x - x) := by
    have h : Few _ (fun x : Word K 1 => -x.out) := Few.iff_ncard.mpr le_rfl
    exact ⟨_, (h.comp (Word.mk 1)).congr fun x => (hf x).symm⟩
  have hp : p ≠ 0 := (resChar K).property.ne_zero
  refine ⟨f, n*n*n, n, ?_, hn⟩
  apply FewAdd.of_postcomp (nsmulAddMonoidHom p) (smul_right_injective (integers K) hp)
  exact (((hn.comp fun z => z.1 + z.2).sub (hn.comp Prod.fst)).sub (hn.comp Prod.snd)).congr
    fun z => by simp; abel

theorem inverse_ell (b : Bool) :
    ∃ f : r.Stamp M b b, ((r.P.sheet b).ell • f - 1).Small := by
  let c := (r.P.sheet b).codec
  obtain ⟨g, m, n, hg, hn⟩ := divmod (r.P.sheet b).K
  let f : r.Stamp M b b := ⟨fun i _ x => Word.mk _ (g (c.int (c.τ x))),
    _, Eventually.of_forall fun i _ =>
      (hg.comp ((c.fewAdd_τ _).postcomp c.int)).postcomp (Word.mk _)⟩
  refine ⟨f, n, Eventually.of_forall fun i a => ?_⟩
  exact ((hn.map (Word.mk (r.height i b))).comp (fun x => c.int (c.τ x))).congr fun x => by
    rw [map_sub, map_nsmul, c.mk_τ, Post.sub_apply, Post.one_apply]
    exact congrArg (· - x) (map_nsmul (Post.app i a x) _ f).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

/-!
# Exchange between chips
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

open EN Period
open scoped Ac

variable [Env] {r : Run} {W u : ℕ → PosReal} {w : r.Spring W}
  (t : w.Tank u) (M : ℕ → Type)

public section

@[expose, implicit_reducible] def X (b : Bool) : t.patchbay.C :=
  t.patchbay.cable (r.chipReplica b)

variable [SortTheorem] [UltraResults]

abbrev port (b : Bool) := t.patchbay.port M (t.X b)
abbrev R := Mor (t.port M false) (t.port M false)

abbrev send (b c : Bool) : r.Stamp M b c →+ Mor (t.port M b) (t.port M c) :=
  t.patchbay.deliver M (t.X b) (t.X c)

/-- Negative-move sends source to target. -/
def exchange (b c : Bool) : Mor (t.port M b) (t.port M c) :=
  t.send M b c (r.kit.t b c)

theorem exchange_def (b c : Bool) :
    t.exchange M b c = t.send M b c (r.kit.t b c) := by rfl

theorem exchange_self (b : Bool) :
    t.exchange M b b = aid _ := by
  rw [exchange_def, Kit.t_self]
  exact t.patchbay.deliver_one M (t.X b)

theorem seq_exchange (b c d : Bool) :
    t.exchange M b c ≫ₐ t.exchange M c d = t.exchange M b d := by
  by_cases h : b = c
  · subst c; rw [exchange_self, Mor.aid_seq]
  by_cases h' : c = d
  · subst d; rw [exchange_self, Mor.seq_aid]
  have : b = d := by cases b <;> cases c <;> cases d <;> simp_all
  subst d
  have he := t.patchbay.deliver_congr M (t.X b) (t.X b) (r.return_small M h)
  rw [t.patchbay.deliver_mul M _ (t.X c), map_neg, map_neg, Mor.neg_seq, Mor.seq_neg,
    neg_neg, Patchbay.deliver_one] at he
  rw [exchange_self]
  exact he

theorem exchange_seq {Y : t.patchbay.PC M} (b c d : Bool) (f : Mor (t.port M d) Y) :
    t.exchange M b c ≫ₐ t.exchange M c d ≫ₐ f = t.exchange M b d ≫ₐ f := by
  rw [← Mor.seq_assoc, seq_exchange]

theorem plain_exchange (p : ∀ i, M i) (b c : Bool) :
    (t.patchbay.const M).map ((t.patchbay.path M p).map (t.exchange M b c)) =
      t.exchange M b c :=
  t.patchbay.deliver_static M (t.X b) (t.X c) (r.kit.t_static b c) p

/-- Value as a first-chip endomorphism. -/
def value (b c : Bool) : Mor (t.port M b) (t.port M c) →+ t.R M where
  toFun f := t.exchange M false b ≫ₐ f ≫ₐ t.exchange M c false
  map_zero' := by simp
  map_add' _ _ := by rw [Mor.add_seq, Mor.seq_add]

theorem value_apply (b c : Bool) (f) :
    t.value M b c f = t.exchange M false b ≫ₐ f ≫ₐ t.exchange M c false := by rfl

theorem value_false (f) : t.value M false false f = f := by
  rw [value_apply, exchange_self, Mor.aid_seq, Mor.seq_aid]

theorem value_aid (b) : t.value M b b (aid _) = 1 := by
  rw [value_apply, Mor.aid_seq, seq_exchange, exchange_self, Mor.one_def]

theorem value_exchange (b c : Bool) : t.value M b c (t.exchange M b c) = 1 := by
  rw [value_apply, seq_exchange, seq_exchange, exchange_self, Mor.one_def]

theorem value_seq (b c d : Bool) (f g) :
    t.value M b d (f ≫ₐ g) = t.value M c d g * t.value M b c f := by
  simp only [value_apply, Mor.mul_def, Mor.seq_assoc, exchange_seq, exchange_self, Mor.aid_seq]

@[expose] def valueEnd (b : Bool) : Mor (t.port M b) (t.port M b) →+* t.R M where
  __ := t.value M b b
  map_one' := t.value_aid M b
  map_mul' _ _ := t.value_seq M b b b _ _

theorem valueEnd_apply (b : Bool) (f) : t.valueEnd M b f = t.value M b b f := by rfl

variable (p : ∀ i, M i)

/-- Project onto constant tracks, via the reference path p. -/
def proj : t.R M →+* t.R M :=
  ((t.patchbay.const M).endHom _).comp ((t.patchbay.path M p).endHom _)

theorem proj_apply (x) : t.proj M p x =
    (t.patchbay.const M).map ((t.patchbay.path M p).map x) := by rfl

theorem proj_proj (x) : t.proj M p (t.proj M p x) = t.proj M p x := by
  rw [proj_apply, proj_apply, Patchbay.path_map_const]

theorem proj_value (b c : Bool) (f) :
    t.proj M p (t.value M b c f) =
      t.value M b c ((t.patchbay.const M).map ((t.patchbay.path M p).map f)) := by
  rw [proj_apply]
  simp only [value_apply, AF.map_seq, plain_exchange]

private def valStamp (b c : Bool) : r.Stamp M b c →+ t.R M :=
  (t.value M b c).comp (t.send M b c)

private theorem val_one (b) : t.valStamp M b b 1 = 1 := by
  change t.value M b b (t.patchbay.deliver M (t.X b) (t.X b) 1) = 1
  rw [Patchbay.deliver_one, value_aid]

private theorem val_mul (b c d) (f g) :
    t.valStamp M b d (f.mul g) = t.valStamp M c d f * t.valStamp M b c g := by
  unfold valStamp send
  rw [AddMonoidHom.comp_apply, t.patchbay.deliver_mul M _ (t.X c), t.value_seq M b c d]
  rfl

private theorem val_t (b c) : t.valStamp M b c (r.kit.t b c) = 1 :=
  t.value_exchange M b c

private theorem val_zero (b c) {f : r.Stamp M b c} (hf : f.Small) :
    t.valStamp M b c f = 0 := by
  unfold valStamp send
  rw [AddMonoidHom.comp_apply, Patchbay.deliver_small _ _ _ _ hf, map_zero]

/-- Post office in macro calibration. -/
def postal : Postal r.kit M (t.R M) where
  ev := t.valStamp M _ _
  ev_one := t.val_one M
  ev_mul := t.val_mul M _ _ _
  ev_zero := t.val_zero M _ _
  ev_t := t.val_t M
  match_coef b c x := by
    by_cases h : b = c
    · subst c; rfl
    have q := t.val_zero M b c (r.return_intertwine M h x)
    rwa [map_sub, t.val_mul M b b c, t.val_mul M b c c, val_t, one_mul, mul_one,
      sub_eq_zero] at q
  unit b := by
    obtain ⟨f, hf⟩ := r.inverse_ell M b
    have q := t.val_zero M b b hf
    rw [map_sub, map_nsmul, nsmul_eq_mul, val_one, sub_eq_zero] at q
    exact ⟨⟨_, _, q, (Nat.cast_commute _ _).eq.symm.trans q⟩, rfl⟩
  proj := t.proj M p
  proj_proj := t.proj_proj M p
  proj_ev {b c f} h := by
    unfold valStamp send
    rw [AddMonoidHom.comp_apply, proj_value, t.patchbay.deliver_static M _ _ h]

theorem postal_ev {b c} (f : r.Stamp M b c) :
    (t.postal M p).ev f = t.value M b c (t.send M b c f) := by rfl

theorem postal_proj : (t.postal M p).proj = t.proj M p := by rfl

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

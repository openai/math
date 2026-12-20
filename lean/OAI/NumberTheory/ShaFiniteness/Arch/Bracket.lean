module

public import OAI.NumberTheory.ShaFiniteness.Arch.Canvas
public import OAI.NumberTheory.ShaFiniteness.Tape.Supported

/-!
# The bracket action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA NumberField Stage Obj Paint

lemma Paint.Rate.mul' {D : Script} {M N : Paint D} (h : Rate M 0) (k : Rate N 0) :
    Rate (M*N) 0 := by simpa using h.mul k

namespace Canvas

variable {D : Script} {S : Square D} {n : ℕ} {w : ℝ} {t : Tape S}
    (c : Canvas t n w)
    {M N : Paint D} {f : D.R}

open Classical in
def bracket (M : Paint D) :=
  if h : ∃ f, Ticket M c.q w (w+w) f then c.compress (t.act h.choose) else 0

variable [t.Register]

lemma bracket_eq {a} (h : Ticket M c.q w a f) (ha : a ≤ w+w) :
    c.bracket M = c.compress (t.act f) := by
  have ht : ∃ f, Ticket M c.q w (w+w) f := ⟨_,h.pad ha⟩
  rw [bracket, dite_eq_left ht]
  exact c.compress_eq ht.choose_spec (h.pad ha)

lemma bracket_tiny (h : Rate M (-w)) : c.bracket M = 0 := by
  rw [c.bracket_eq (Ticket.tiny c.wide.le (add_nonneg c.wide.le c.wide.le) h) le_rfl]
  apply c.compress_zero
  exact Ticket.tiny c.wide.le (add_nonneg c.wide.le c.wide.le) Rate.zero

lemma bracket_zero : c.bracket 0 = 0 := c.bracket_tiny Rate.zero

lemma commute_gate (M : Paint D) (g) : Commute (t.act (Op.gate g)) (c.bracket M) := by
  unfold bracket
  split
  · rename_i h
    exact c.tiles.commute_keep
      (fun i => c.palette.commute i (Op.good_gate g) (by simp))
      (t.act_commute (Op.rat_gate g) h.choose_spec.rat (h.choose_spec.pure.commute g).symm) _
  · exact .zero_right _

lemma stable_bracket {X : t.Cut} (hx : t.Cheap X) (hs : t.Sp X) (M : Paint D) :
    (c.bracket M).Stable X := by
  unfold bracket
  split
  · rename_i h
    exact c.tiles.stable_keep (fun i => c.palette.cheap i hx)
      (hs.stable h.choose_spec.rat h.choose_spec.pure) _
  · exact .zero

lemma bracket_slow {a} (hf : f.Good D.n) (hp : f.Pure)
    (hc : f.cost D.n ≤ a) (ha : a ≤ w+w) :
    c.bracket (wet D (D.pow c.q (-a) * f)) = c.compress (t.act (D.pow c.q (-a) * f)) :=
  c.bracket_eq (Ticket.slow c.wide.le hf hp hc) ha

lemma bracket_wet (hf : f.Good D.n) (hp : f.Pure) (hc : f.cost D.n ≤ 0) :
    c.bracket (wet D f) = t.act f := by
  have e := c.bracket_slow hf hp hc (add_nonneg c.wide.le c.wide.le)
  rw [neg_zero,D.pow_zero,one_mul] at e
  rw [e]
  exact c.tiles.keep_self fun _ _ h => congrArg Stripe.stripe
    (c.tiles.cell_diag (fun i => c.palette.commute i hf hc) h)

lemma bracket_one : c.bracket 1 = 1 := by
  rw [← wet_one, c.bracket_wet Op.good_one Op.pure_one (by simp), t.act_one]

lemma bracket_mask (p : IPred D.S) :
    c.bracket (wet D (Op.mask p)) = t.act (Op.mask p) :=
  c.bracket_wet (Op.good_mask ..) (Op.pure_mask p) (Op.cost_mask ..).le

private lemma ticket (h : Ticket M c.q w w f) : c.bracket M = c.compress (t.act f) :=
  c.bracket_eq h (le_add_of_nonneg_right c.wide.le)

variable [IsTotallyComplex D.K]

lemma bracket_mul (h : Rate M 0) (k : Rate N 0) :
    c.bracket (M*N) = c.bracket M * c.bracket N := by
  obtain ⟨f,hf⟩ := exists_ticket c.q c.wide.le h
  obtain ⟨g,hg⟩ := exists_ticket c.q c.wide.le k
  rw [c.bracket_eq (hf.mul hg) le_rfl, c.ticket hf, c.ticket hg, c.compress_mul hf hg]

lemma bracket_add (h : Rate M 0) (k : Rate N 0) :
    c.bracket (M+N) = c.bracket M + c.bracket N := by
  obtain ⟨f,hf⟩ := exists_ticket c.q c.wide.le h
  obtain ⟨g,hg⟩ := exists_ticket c.q c.wide.le k
  rw [c.ticket (hf.add hg), c.ticket hf, c.ticket hg, t.act_add hf.rat hg.rat]
  exact c.tiles.keep_add ..

lemma bracket_sub (h : Rate M 0) (k : Rate N 0) :
    c.bracket (M-N) = c.bracket M - c.bracket N := by
  rw [eq_sub_iff_add_eq, ← c.bracket_add (h.sub k) k, sub_add_cancel]

lemma commute_bracket (h : Rate M 0) (k : Rate N 0) (e : Commute M N) :
    Commute (c.bracket M) (c.bracket N) := by
  rw [Commute, SemiconjBy, ← c.bracket_mul h k,e.eq,c.bracket_mul k h]

lemma bracket_sum {ι : Type*} {g : ι → Paint D} {s : Finset ι}
    (h : ∀ i ∈ s, Rate (g i) 0) :
    c.bracket (∑ i ∈ s, g i) = ∑ i ∈ s, c.bracket (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c.bracket_zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, c.bracket_add h.1 (Rate.sum h.2), ih h.2, Finset.sum_insert hi]

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch

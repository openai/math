module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Probe

/-!
# Probing along an axis

We prove invariance of order under similarity, by adding a line
and repeatedly blowing up along the zero point on the axis.
Everything works also starting with a permissible center
instead of the closed point of the germ: order along the
center is invariant too.

Here is the count. Suppose p has order at least r+1, while
q has order at least r, with r at least the mark m.
After N blows there is a wall with p in order at least
N(r+1-m), a multiple of m if N was. Thus q is also in that
order by peeling the wall. This forces q's residual (after
removing a factor of degree N(r-m)) into order at least r+1
if N was chosen large. Working back down, control of derivative
ideals now gives order at least r+1 for q itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q} {s : Move P Q}
  {L C T I J : Ideal P.A} {F S : Finset ℕ} {c l d n : ℕ}
  {m : ℕ+} {p q : Problem P m}

namespace Axis

/-- p in residual order at least m+d after n steps. L is
the axis, T the transverse wall ideal (initially the zero section),
I the residual ideal. -/
structure Along (p : Problem P m) (L T I : Ideal P.A) (d n : ℕ) : Prop where
  le : p.H ≤ L
  factor : Same p.H p.I (T ^ (n*d) * I)
  order : I ≤ fil p.H L ((m:ℕ)+d)


namespace Along

lemma accept (a : Along p L T I d n) : p.Accept L :=
  ⟨a.le, a.factor.fil_iff.mpr (Ideal.mul_le_right.trans
    (a.order.trans (fil_anti (Nat.le_add_right ..))))⟩

lemma wall (a : Along p L T I d n) :
    p.I ≤ fil p.H (p.H ⊔ T) (n*d) := by
  rw [fil_sup, a.factor.le_iff le_sup_left]
  exact Ideal.mul_le_left.trans le_sup_right

lemma next (a : Along p L T I d n) (h : Neat p.H) (le : L ≤ s.C)
    (e : T.map s.φ = s.E) :
    Along (p.turn s) (s.strict L) s.E (s.ctrl p.H ((m:ℕ)+d) I) d (n+1) := by
  have lc := a.le.trans le
  refine ⟨s.strict_mono a.le, ?_, s.ctrl_le_fil h lc le a.order⟩
  let I' := s.ctrl p.H ((m:ℕ)+d) I
  change Same (s.strict p.H) (s.ctrl p.H m p.I) (s.E ^ ((n+1)*d) * I')
  have ct : s.Carries p.H 0 (T ^ (n*d)) (s.E ^ (n*d)) := by
    simpa only [Ideal.map_pow, e] using
      (s.carries_map (H := p.H) (I := T ^ (n*d)))
  have ci : s.Carries p.H m I (s.E ^ d * I') := by
    simpa only [Nat.add_sub_cancel_left] using
      (s.carries_ctrl (a.order.trans (fil_mono le_rfl le))).drop (Nat.le_add_right ..)
  have cm := (ct.mul ci).change a.factor.symm Same.refl
  rw [zero_add, ← mul_assoc, ← pow_add, ← Nat.succ_mul] at cm
  rw [cm.ctrl_eq h lc]
  exact Same.add_left.symm

end Along

private lemma terminal (probes : Probes k) (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hc : Neat (L ⊔ T)) (ne : L ⊔ T ≠ ⊤)
    (wall : ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  obtain ⟨i, hi, rfl⟩ := wall
  obtain ⟨r, er⟩ : ∃ r, n*(d+1) = (r+1) * (m:ℕ) :=
    ⟨((m:ℕ)+d+1)*d + ((m:ℕ)+d), by rw [count]; ring⟩
  have le := sup_le_sup a.le (le_refl (B.wall i))
  have ho := a.wall
  rw [er] at ho
  have hpq := (sim.peel probes hp hq hi rfl (proper_of_le le ne) r ho).2
  rw [← er, mul_add, mul_one] at hpq
  have ho' := hpq.trans (fil_mono le_rfl le)
  have lc : q.H ≤ L ⊔ B.wall i := b.le.trans le_sup_left
  have hz : Flag q.H (L ⊔ B.wall i) := ⟨hq.neat, hc, lc⟩
  have g := (hq.meets.grade hi lc ne le_sup_right).pow hz (n*d)
  rw [mul_one] at g
  rw [b.factor.fil_iff, g.mul_le_iff hz, Nat.add_sub_cancel_left] at ho'
  refine ho'.trans (fil_anti ?_)
  nth_rw 1 [count]
  exact Nat.le_mul_of_pos_right _ m.pos

private lemma iterate (probes : Probes k) (N : ℕ)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hl : Fits B S L l) (ht : Clean T 1)
    {A : Finset ℕ} (hc : Fits B A (L ⊔ T) (l+1))
    (ne : L ⊔ T ≠ ⊤)
    (wall : 0 < n → ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n + N = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  induction N generalizing P n A with
  | zero =>
    rw [add_zero] at count
    exact terminal probes sim hp hq hc.neat ne
      (wall (by rw [count]; exact Nat.mul_pos (Nat.succ_pos _) m.pos)) a b count
  | succ N ih =>
    obtain ⟨Q, s, w⟩ := probes.watch ht rfl hl.neat
      (hl.clean.cuts ht hc.clean) hc.neat ne
    have center : B.Center A s.C := ⟨_, w.center ▸ hc⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have le : L ≤ s.C := le_sup_left.trans w.center.ge
    have ex := w.exceptional ne rfl
    have ap := a.accept.mono le
    have bq := b.accept.mono le
    have hl' := x.fits hl le
    have hq' := Problem.fit_turn hq x bq
    have hc' : Fits B' (insert B.n S) (s.strict L ⊔ s.E) (l+1) := by
      rw [← x.new]
      exact hl'.wall (B'.mem_labels.mpr (by rw [x.next]; exact Nat.lt_succ_self _))
        (fun hn => lt_irrefl _ (B.mem_labels.mp (hl.labels hn)))
    have result := ih (sim.turn x ap)
      (Problem.fit_turn hp x ap) hq' hl' s.clean_E hc' (w.proper ne)
      (fun _ => ⟨B.n, fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn)), x.new.symm⟩)
      (a.next hp.neat le ex) (b.next hq.neat le ex) (by omega)
    exact s.order_le_center ⟨hq.neat, hc.neat, b.le.trans le_sup_left⟩ bq.le
      (b.order.trans (fil_mono le_rfl le))
      ⟨hq'.neat, hc'.neat, (s.strict_mono b.le).trans le_sup_left⟩ w.reflects result

variable {U : Ideal Q.A}

private lemma along_line (line : s.Line U) (le : p.H ≤ C)
    (hi : p.I ≤ fil p.H C ((m:ℕ)+d)) :
    Along (p.turn s) (s.strict C) U (s.ctrl p.H ((m:ℕ)+d) p.I) d 0 := by
  refine ⟨s.strict_mono le, ?_, ?_⟩
  · change Same _ (s.ctrl _ _ _) _
    rw [zero_mul, pow_zero, one_mul, s.ctrl_passive line.passive p.le,
      s.ctrl_passive line.passive p.le]
  · change _ ≤ fil (s.strict p.H) _ _
    rw [s.ctrl_passive line.passive p.le, s.strict_passive line.passive,
      s.strict_passive line.passive, ← map_fil]
    exact Ideal.map_mono hi

private lemma fits_line (line : s.Line U) (x : Cross B B' s ∅)
    (hc : Fits B S C l) :
    Fits B' S (s.strict C ⊔ U) (l+1) := by
  have h := x.fits hc (by rw [line.passive]; exact le_top)
  refine ⟨h.labels, h.le.trans le_sup_left, fun T hd => ?_⟩
  have eq : B'.zone T = (B.zone T).map s.φ := by
    simp only [Border.zone, Finset.sup_eq_iSup, Ideal.map_iSup, x.map_passive line.passive]
  rw [sup_right_comm, eq, s.strict_passive line.passive,
    ← Ideal.map_sup, Nat.add_right_comm l 1]
  exact line.clean (hc.meets T hd)

lemma step (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (ne : C ≠ ⊤)
    (ple : p.H ≤ C) (qle : q.H ≤ C)
    (hp' : p.I ≤ fil p.H C ((m:ℕ)+d+1))
    (hq' : q.I ≤ fil q.H C ((m:ℕ)+d)) :
    q.I ≤ fil q.H C ((m:ℕ)+d+1) := by
  obtain ⟨l,hc⟩ := center
  obtain ⟨Q,s,U,line⟩ := probes.line P
  have ctr : B.Center ∅ s.C := line.passive ▸ Border.center_top (Finset.empty_subset _)
  obtain ⟨B', x⟩ := ctr.exists_cross
  have le : C ≤ s.C := line.passive ▸ le_top
  have ap : p.Accept s.C := line.passive ▸ p.accepts_top
  have bq : q.Accept s.C := line.passive ▸ q.accepts_top
  have hc' := fits_line line x hc
  have hq'' := Problem.fit_turn hq x bq
  have ht : Clean U 1 := by
    simpa only [Ideal.map_bot, bot_sup_eq] using line.clean clean_bot
  have ref : (s.strict C ⊔ U).comap s.φ ≤ C := by
    rw [s.strict_passive line.passive]; exact line.reflects C
  have result := iterate (d := d) probes _ (sim.turn x ap)
    (Problem.fit_turn hp x ap) hq'' (x.fits hc le) ht hc' (proper_of_reflects _ ref ne)
    (fun hn => ((Nat.lt_irrefl _) hn).elim)
    (along_line line ple (by rwa [← add_assoc]))
    (along_line line qle hq') (zero_add _)
  exact s.order_le_center ⟨hq.neat,hc.neat,qle⟩ bq.le
    (hq'.trans (fil_mono le_rfl le))
    ⟨hq''.neat,hc'.neat,(s.strict_mono qle).trans le_sup_left⟩ ref result

end Axis

lemma Similar.order_of_probes (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C)
    (ho : p.I ≤ fil p.H C n) :
    q.I ≤ fil q.H C n := by
  by_cases ne : C = ⊤
  · rw [ne, fil_top_right]; exact le_top
  have b := (sim.accept center).mp a
  rcases le_total n (m:ℕ) with h|h
  · exact b.order.trans (fil_anti h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact b.order
  | succ d ih =>
    exact Axis.step probes sim hp hq center ne a.le b.le ho
      (ih (ho.trans (fil_anti (Nat.le_succ _))))

end OAI.NumberTheory.Transcendence.Resolution

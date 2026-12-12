module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Problem

/-!
# Probing a problem

This file and `Axis` implement the Hironaka trick: a similarity
forces equality of orders on the cosupport, at least when dimensions
and marks agree. We isolate the two geometric inputs as `Probes`.

Here we analyze the terminal phase of the probe: testing order
along a wall, in units of the mark. In `Axis` we build up a wall
of sufficiently high order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {s : Move P Q}
  {H C I T : Ideal P.A} {c n : ℕ}

/-- Adding a variable with zero section T. -/
structure Move.Line (s : Move P Q) (T : Ideal Q.A) : Prop where
  passive : s.C = ⊤
  clean : ∀ ⦃H c⦄, Clean H c → Clean (H.map s.φ ⊔ T) (c+1)
  reflects : ∀ (H : Ideal P.A), (H.map s.φ ⊔ T).comap s.φ ≤ H

/-- Blowing up along C and observing at the strict transform of H.
Here C has codimension one more than H. -/
structure Move.Watch (s : Move P Q) (H C : Ideal P.A) : Prop where
  center : s.C = C
  reflects : (s.strict H ⊔ s.E).comap s.φ ≤ C

structure Probes (k : Type) [Field k] [CharZero k] : Prop where
  line : ∀ P : Place k, ∃ Q, ∃ s : Move P Q, ∃ T, s.Line T
  watch : ∀ {P : Place k} {H C T : Ideal P.A}, Clean T 1 → C = H ⊔ T →
    Neat H → Cuts H T → Neat C → C ≠ ⊤ →
    ∃ Q, ∃ s : Move P Q, s.Watch H C


lemma proper_of_reflects (φ : P.A →+* Q.A) {C' : Ideal Q.A}
    (href : C'.comap φ ≤ C) (ne : C ≠ ⊤) : C' ≠ ⊤ := by
  intro he
  rw [he, Ideal.comap_top] at href
  exact ne (top_unique href)

lemma fil_sup : fil H (H ⊔ T) n = H ⊔ T^n :=
  ((Same.add_left (H := H) (I := T)).symm).pow _

namespace Move

/-- Nonincrease through level n at a center, if the new testing ideal
contracts into the old one. -/
lemma order_le_center (s : Move P Q) (h : Flag H C) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n)
    {C' : Ideal Q.A} (h' : Flag (s.strict H) C')
    (href : C'.comap s.φ ≤ C)
    (ho : s.ctrl H n I ≤ fil (s.strict H) C' (n+1)) :
    I ≤ fil H C (n+1) := by
  rw [h.detect_order]
  apply le_trans _ href
  apply Ideal.map_le_iff_le_comap.mp
  exact s.map_le_ctrl.trans
    ((s.ctrl_jets_le h.left le hi le_rfl).trans (h'.detect_order.mp ho))

lemma Watch.proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ⊔ s.E ≠ ⊤ :=
  proper_of_reflects s.φ w.reflects ne

lemma Watch.strict_proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ≠ ⊤ :=
  proper_of_le le_sup_left (w.proper ne)

lemma Watch.exceptional (w : s.Watch H C) (ne : C ≠ ⊤) (e : C = H ⊔ T) :
    T.map s.φ = s.E := by
  have eq : s.C = H ⊔ T := w.center.trans e
  have ht : T ≤ s.C := le_sup_right.trans eq.ge
  have st : s.strict T = ⊤ := by
    by_contra hn
    apply sup_proper (w.strict_proper ne) hn
    rw [← s.strict_sup (le_sup_left.trans eq.ge) ht, ← eq, s.strict_center]
  rw [s.map_eq ht, st, Ideal.mul_top]

lemma Watch.recover (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T) :
    (s.strict H ⊔ s.E^n).comap s.φ ≤ H ⊔ T^n := by
  obtain ⟨a, rfl⟩ := t.exists_generator
  have le : H ≤ s.C := le_sup_left.trans (w.center.trans e).ge
  have eg : van (s.φ a) = s.E := (map_van ..).symm.trans (w.exceptional ne e)
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, sup_top_eq, sup_top_eq]; exact le_top
  | succ n ih =>
    intro f hf
    have h0 : f ∈ H ⊔ van a := e.le (w.reflects ((Ideal.comap_mono
      (sup_le_sup le_rfl (Ideal.pow_le_self (Nat.succ_ne_zero _)))) hf))
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h0
    obtain ⟨y,rfl⟩ := mem_van_iff.mp hy
    have hfx : s.φ x ∈ s.strict H := s.map_le_strict (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.mem_comap, map_add, map_mul,
      Ideal.add_mem_iff_right _ (Submodule.mem_sup_left hfx), pow_succ',
      (s.cuts_strict h le).mul_mem_iff eg, ← Ideal.mem_comap] at hf
    obtain ⟨z,hz,b,hb,rfl⟩ := Submodule.mem_sup.mp (ih hf)
    rw [mul_add, ← add_assoc, pow_succ']
    exact Ideal.add_mem _ (Submodule.mem_sup_left (H.add_mem hx (H.mul_mem_left _ hz)))
      (Submodule.mem_sup_right (Ideal.mul_mem_mul (mem_van _) hb))

/-- At this observation point, the order along C drops by
the marking. -/
lemma Watch.drop (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T)
    {m : ℕ} (hi : I ≤ fil H C m) (r : ℕ) :
    s.ctrl H m I ≤ fil (s.strict H) (s.strict H ⊔ s.E) r ↔
    I ≤ fil H C (m+r) := by
  have hi' : I ≤ fil H s.C m := by rwa [w.center]
  have carries := (s.carries_ctrl hi').same
  have cut := (s.cuts_strict h (le_sup_left.trans (w.center.trans e).ge)).pow m
  rw [fil_sup]
  constructor
  · intro hq
    rw [e, fil_sup]
    apply le_trans _ (w.recover h ne t e)
    apply Ideal.map_le_iff_le_comap.mp
    rw [carries.le_iff le_sup_left]
    refine (Ideal.mul_mono le_rfl hq).trans ?_
    rw [pow_add, Ideal.mul_sup]
    exact sup_le_sup Ideal.mul_le_right le_rfl
  · intro ho
    apply cut.cancel_le
    rw [← carries.le_iff le_sup_left, ← pow_add]
    apply (Ideal.map_mono ho).trans
    rw [← w.center, fil, Ideal.map_sup, Ideal.map_pow]
    exact sup_le_sup s.map_le_strict le_rfl

end Move

namespace Similar

variable {B : Border P} {F : Finset ℕ} {i : ℕ} {m : ℕ+} {p q : Problem P m}

/-- At a nonfrozen wall: if the restriction of the wall to one
space is an accepted center, it agrees with the restriction to
the other space. -/
lemma wall_eq (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i)
    (ne : C ≠ ⊤) (a : p.Accept C) :
    q.Accept C ∧ C = q.H ⊔ B.wall i := by
  subst C
  have old := B.old (proper_of_le le_sup_right ne)
  have wf := hp.wall old hi
  have b := (sim.accept (S := insert i F) ⟨_, wf⟩).mp a
  exact ⟨b, ((hq.wall old hi).clean.eq_of_le wf.clean
    (sup_le b.le le_sup_right) ne).symm⟩

/-- Reading orders in units of the marking by blowing up
repeatedly along a wall. -/
lemma peel (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i) (ne : C ≠ ⊤)
    (r : ℕ) (ho : p.I ≤ fil p.H C ((r+1) * (m : ℕ))) :
    C = q.H ⊔ B.wall i ∧ q.I ≤ fil q.H C ((r+1) * (m : ℕ)) := by
  induction r generalizing P i with
  | zero =>
    rw [zero_add, one_mul] at ho ⊢
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne ⟨le_sup_left.trans eq.ge, ho⟩
    exact ⟨e, b.order⟩
  | succ r ih =>
    rw [add_mul, one_mul, add_comm _ (m : ℕ)] at ho ⊢
    have a : p.Accept C :=
      ⟨le_sup_left.trans eq.ge, ho.trans (fil_anti (Nat.le_add_right ..))⟩
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne a
    have old := B.old (proper_of_le (le_sup_right.trans eq.ge) ne)
    have wf : Fits B (insert i F) C (c+1) := eq ▸ hp.wall old hi
    obtain ⟨Q,s,w⟩ := probes.watch (B.clean_wall i) eq hp.neat (hp.meets.cuts hi) wf.neat ne
    have center : B.Center (insert i F) s.C := ⟨_, w.center ▸ wf⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have a' := w.center.symm ▸ a
    have b' := w.center.symm ▸ b
    have fresh : B.n ∉ F := fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn))
    obtain ⟨e', hq'⟩ := ih (sim.turn x a')
      (Problem.fit_turn hp x a') (Problem.fit_turn hq x b')
      fresh (by rw [x.new]; rfl) (w.proper ne)
      ((w.drop hp.neat ne (B.clean_wall i) eq a.order _).mpr ho)
    -- Thus the very same observation point works to read q.
    rw [x.new] at e'
    change _ = s.strict q.H ⊔ s.E at e'
    have wq : s.Watch q.H C := ⟨w.center, by rw [← e']; exact w.reflects⟩
    rw [e'] at hq'
    exact ⟨e, (wq.drop hq.neat ne (B.clean_wall i) e b.order _).mp hq'⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution

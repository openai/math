module

public import OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh.Beat
public import OAI.NumberTheory.Langlands.TokensStack
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Polished
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Pinch
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Viewer-level multi-slot freshness

Internalization of a stack of independently stored competitors.
This works because we can successively provide isomorphisms to
passive batteries/spigots away from storage supports of other
competitors, and thus see the entire competing stack as isomorphic
to a passive one. Thus `Match.best` lifts to a viewer-level statement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} {X Y Z R : B.N} {r b : B.S.Region}

variable {T R' T' : B.N}

/-! ## Emission on each battery slot -/

/-- Change parameter. -/
def emit (w : Tap e Y R) (f : Mor Y Z) : Tap e Z R :=
  w ≫ₐ e.eval.map (f ▷ₐ R)

/-- Invoke on left slot of a two-slot battery. -/
def padR (w : Tap e Y R) (T) : Tap e Y (R ⊗ₒ T) :=
  e.active.wr w T ≫ₐ e.eval.map (tAssoc ..).hom

/-- Invoke on right slot. -/
def padL (R) (w : Tap e Y T) : Tap e Y (R ⊗ₒ T) :=
  e.eval.map (tBraid ..).hom ≫ₐ padR w R ≫ₐ
    e.active.wl Y (e.eval.map (tBraid ..).hom)

def sumSlots (w : Tap e Y R) (a : Tap e Y T) : Tap e Y (R ⊗ₒ T) :=
  padR w T + padL R a

/-- Combined multiplier. -/
def stack (w : Tap e Y R) (a : Tap e Z T) : Tap e (bip Y Z) (R ⊗ₒ T) :=
  sumSlots (emit w bip.inl) (emit a bip.inr)

section
variable (w : Tap e Y R)

theorem emit_emit (f : Mor Y Z) (g : Mor Z X) :
    emit (emit w f) g = emit w (f ≫ₐ g) := by
  rw [emit, emit, emit, Mor.seq_assoc, wr_seq, e.eval.map_seq]

theorem emit_padR (T : B.N) (f : Mor Y Z) :
    emit (padR w T) f = padR (emit w f) T := by
  unfold emit padR
  rw [Mor.seq_assoc, e.active.wr_seq, e.active.wr_passive, Mor.seq_assoc,
    ← e.eval.map_seq, ← e.eval.map_seq, tAssoc_nat, tMap_aid]

theorem emit_padL (T : B.N) (f : Mor Y Z) :
    emit (padL T w) f = padL T (emit w f) := by
  rw [padL, padL, ← emit_padR]
  unfold emit
  rw [Mor.seq_assoc, Mor.seq_assoc, e.active.wl_natural, Mor.seq_assoc]

theorem emit_sumSlots (a : Tap e Y T) (f : Mor Y Z) :
    emit (sumSlots w a) f = sumSlots (emit w f) (emit a f) := by
  rw [sumSlots, sumSlots, ← emit_padL, ← emit_padR]
  exact Mor.add_seq ..

theorem stack_fst (a : Tap e Z T) :
    emit (stack w a) bip.fst = padR w T := by
  rw [stack, emit_sumSlots, emit_emit, emit_emit, bip.inl_fst, bip.inr_fst]
  simp [emit, sumSlots, padL, padR]

theorem stack_snd (a : Tap e Z T) :
    emit (stack w a) bip.snd = padL R a := by
  rw [stack, emit_sumSlots, emit_emit, emit_emit, bip.inl_snd, bip.inr_snd]
  simp [emit, sumSlots, padR]

end

/-- Reading a projection, e.g. to invoke a slot of a stack: we can
test on the projected emission. -/
theorem Test.pull {x z F} (t : Test e Y r x z F) (p : Mor X Y) :
    Test e X r x z (fun R w => F R (emit w p)) := by
  induction t with
  | const h s => exact .const h s
  | add _ _ ih jh => exact .add ih jh
  | seq _ _ ih jh => exact .seq ih jh
  | @lin x z f h s =>
    have hf : Step x z (e.eval.map (_ ◁ₐ p) ≫ₐ f) := by
      intro n _
      rw [Mor.seq_assoc, h, SpinFresh.seq_ns, raₐ% e.active.wr_natural]
    convert Test.lin hf ((e.store.supports_passive _ _).seq s) using 1
    funext R w
    rw [linear, linear, emit, e.active.wl_seq, e.active.wl_passive, Mor.seq_assoc,
      ← raₐ% e.eval.map_seq,
      e.active.wr_seq, e.active.wr_passive, ← raₐ% e.eval.map_seq, tAssoc_inv_nat]

theorem replay_post (v : Spigot Y) (f : Mor Y Z) :
    replay e (v.post f) = emit (replay e v) f :=
  e.eval.map_seq ..

theorem replay_plus (v u : Spigot Y) :
    replay e (v.plus u) = sumSlots (replay e v) (replay e u) := by
  unfold replay sumSlots padL padR
  rw [e.active.wr_passive, e.active.wr_passive, e.active.wl_passive]
  simp only [← e.eval.map_seq, ← e.eval.map_add]
  rfl

theorem replay_stack (v : Spigot Y) (u : Spigot Z) :
    replay e (v.stack u) = stack (replay e v) (replay e u) := by
  refine (replay_plus (v.post bip.inl) (u.post bip.inr)).trans ?_
  exact congrArg₂ sumSlots (replay_post ..) (replay_post ..)

/-! ## Intertwining -/

variable {w : Tap e Y R} {w' : Tap e Y R'} {a : Tap e Y T} {a' : Tap e Y T'}
  {i : Arr e R R'} {j : Arr e T T'}

private theorem own (h : Square w w' i) (T : B.N) :
    Square (padR w T) (padR w' T) (e.active.wr i T) := by
  unfold Square at *
  rw [padR, padR, Mor.seq_assoc, ← e.active.w_assoc,
    ← raₐ% e.active.wr_seq, h, raₐ% e.active.wr_seq]

private theorem other (c : e.active.Commute w j) :
    Square (padR w T) (padR w T') (e.active.wl R j) := by
  rw [Square, padR, padR, Mor.seq_assoc, ← e.active.wl_assoc, raₐ% c.eq]

private theorem both {k : Arr e (R ⊗ₒ T) (R' ⊗ₒ T')} {l : Arr e (T ⊗ₒ R) (T' ⊗ₒ R')}
    (h : Square (padR w T) (padR w' T') k)
    (g : Square (padR a R) (padR a' R') l)
    (u : k ≫ₐ e.eval.map (tBraid ..).hom = e.eval.map (tBraid ..).hom ≫ₐ l)
    (v : l ≫ₐ e.eval.map (tBraid ..).hom = e.eval.map (tBraid ..).hom ≫ₐ k) :
    Square (sumSlots w a) (sumSlots w' a') k := by
  unfold Square at *
  rw [sumSlots, sumSlots, Mor.add_seq, h, Mor.seq_add, padL, padL,
    Mor.seq_assoc, Mor.seq_assoc, ← e.active.wl_seq, ← v, e.active.wl_seq, raₐ% g, raₐ% u]

/-- Change the left battery, then the right. -/
private theorem squareSum (h : Square w w' i) (g : Square a a' j)
    (c : e.active.Commute a i) (c' : e.active.Commute w' j) :
    Square (sumSlots w a) (sumSlots w' a') (e.active.map i j) := by
  have x := both (own h T) (other c) (e.active.wr_braid ..) (e.active.wl_braid ..)
  have y := both (other c') (own g R') (e.active.wl_braid ..) (e.active.wr_braid ..)
  unfold Square at *
  rw [Active.map, e.active.wl_seq, raₐ% x, y, Mor.seq_assoc]

/-! ## Competitions and win theorem -/

open PIT
variable {v : Spigot Y} {p : Lamp B}

/-- Match via equivalence to a passive one off fixed tiny supports. -/
def ActiveMatch (b : B.S.Region) (v : Spigot Y) (w : Tap e Y R) : Prop :=
  Passify b (SpinFresh.Match B.rank v) w

/-- Thus viewer-level maximum by the passive match theorem. -/
theorem ActiveMatch.best (hp : p.Full) {w : Tap p.eye Y R} (m : ActiveMatch b v w)
    {x z F} (t : Test p.eye Y r x z F) (hd : Disjoint b r) :
    (len _).rk (F R w) ≤ (len _).rk (F v.carrier (replay p.eye v)) := by
  obtain ⟨d⟩ := hp.runs
  exact Passify.best d m (fun _ h _ _ _ g => h.best (TokensMS.spec hp d) g) t hd

theorem ActiveMatch.leaf (hp : p.Full) (h : Fire.Open B.rank v)
    {w : Tap p.eye Y R} (hs : p.eye.store.Supports b w) (hr : B.rank R = 1) :
    ActiveMatch b v w :=
  passify hp hs fun _ hu => TokensMS.matchesOpen h (hu.trans hr)

theorem ActiveMatch.post (m : ActiveMatch b v w) (f : Mor Y Z) :
    ActiveMatch b (v.post f) (emit w f) := by
  unfold ActiveMatch at *
  refine ⟨m.supp.seq (e.store.supports_passive _ _), fun ht hd => ?_⟩
  obtain ⟨u, k, hu, hk, g⟩ := m.off ht hd
  refine ⟨_, k, hu.post f, hk, ?_⟩
  unfold Square at *
  rw [replay_post, emit, emit, Mor.seq_assoc, ← e.active.wl_natural, raₐ% g]
  rfl

theorem ActiveMatch.plus {v' : Spigot Y}
    (m : ActiveMatch b v w) (n : ActiveMatch r v' a) (hd : Disjoint b r) :
    ActiveMatch (b ⊔ r) (v.plus v') (sumSlots w a) := by
  unfold ActiveMatch at *
  constructor
  · intro i j h
    simp only [sumSlots, padR, padL, Stored.move_add, Stored.move_seq,
      Stored.move_passive, Stored.move_wr, Stored.move_wl,
      m.supp.mono le_sup_left h, n.supp.mono le_sup_right h]
  intro t ht h
  obtain ⟨s, hs, le, ha⟩ := n.supp.shrink
  -- First battery change also away from the second competitor.
  obtain ⟨u, k, hu, hk, f⟩ :=
    m.off (ht.sup hs) ((h.mono_left le_sup_left).sup_right (hd.mono_right le))
  -- Second battery change.
  obtain ⟨u', l, hu', hl, g⟩ := n.off ht (h.mono_left le_sup_right)
  refine ⟨_, e.active.mapIso k l, hu.plus hu', ?_, ?_⟩
  · exact (hk.mono (compl_le_compl le_sup_left)).map hl
  rw [replay_plus]
  exact squareSum f g (ha.commute hk (disjoint_compl_right.mono_left le_sup_right))
    (.passive_left ..)

theorem ActiveMatch.stack {v' : Spigot Z} {a : Tap e Z T}
    (m : ActiveMatch b v w) (n : ActiveMatch r v' a) (hd : Disjoint b r) :
    ActiveMatch (b ⊔ r) (v.stack v') (stack w a) :=
  (m.post _).plus (n.post _) hd

end OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh

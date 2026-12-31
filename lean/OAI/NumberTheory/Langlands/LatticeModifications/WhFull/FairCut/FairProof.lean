module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Drive
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Ladder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select

/-!
# Strict and padded fairness

Starting from strict squeeze evidence and (for loose prices) a
continuation paying across fresh expansions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open scoped Topology Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

-- Comparing lengths up to o(1).
def Under (s : Station I) (f g : I → ℝ) : Prop :=
  ∃ e, Tendsto e s.U.f (𝓝 0) ∧ ∀ i, f i ≤ g i + e i

section
variable {f g k : I → ℝ}

theorem Under.trans (h : Under s f g) (j : Under s g k) : Under s f k := by
  obtain ⟨a, t, l⟩ := h
  obtain ⟨b, u, m⟩ := j
  exact ⟨fun i => b i + a i, by simpa using u.add t, fun i =>
    (l i).trans (by rw [← add_assoc]; exact add_le_add_left (m i) _)⟩

end

section

variable {X Y : ∀ i, (p i).C} {U V W : ∀ i, Sb (X i)}

theorem st (h : Subtle s p U V) (k : Subtle s p V W) : Subtle s p U W :=
  squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).gap_triangle _ _ _)
    (by simpa only [Lamp.gap, add_zero] using Tendsto.add h k)

theorem push (f : ∀ i, Mor (X i) (Y i)) (h : Subtle s p U V) :
    Subtle s p (fun i => (f i).push (U i)) (fun i => (f i).push (V i)) :=
  squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).gap_push ..) h

theorem reflect {f : ∀ i, Mor (X i) (Y i)} (k : Thin s p (fun i => (f i).ker.obj))
    (h : Subtle s p (fun i => (f i).push (U i)) (fun i => (f i).push (V i))) :
    Subtle s p U V :=
  squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).gap_show (f i) _ _)
    (by simpa only [Lamp.gap, add_zero] using Tendsto.add h k)

variable (c : CostsLength p)

abbrev size (U : ∀ i, Sb (X i)) (i) := (len _).sb (U i)

include c

theorem under (h : Subtle s p U V) : Under s (size U) (size V) := by
  refine ⟨_, h, fun i => ?_⟩
  have le := (p i).ν_le_gap (U i) (V i)
  rw [c, c] at le
  exact le

theorem reverse (h : Subtle s p U V) (k : Under s (size V) (size U)) :
    Subtle s p V U := by
  obtain ⟨e, t, l⟩ := k
  have g := Tendsto.add h t
  rw [add_zero] at g
  refine squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => ?_) g
  rw [c, c]
  apply le_of_add_le_add_right (a := (len _).sb (U i ⊓ V i))
  have vu := (len _).sb_push_add (U i).proj (V i)
  have uv := (len _).sb_push_add (V i).proj (U i)
  rw [Sb.ker_proj, inf_comm] at vu
  rw [Sb.ker_proj] at uv
  rw [add_right_comm _ (e i)]
  exact le_trans (le_of_eq vu) ((l i).trans (add_le_add_left uv.symm.le _))

end

variable {a b d : Batch M.N} {f : Tape M a b}

section
variable {U : ∀ i, Sb (glow p a i)}

theorem lesser (c : CostsLength p) (n : f.Neutral s p) :
    Under s (size U) (size (fun i => (f.map p i).push (U i))) := by
  refine ⟨_, n.1, fun i => ?_⟩
  rw [c, size, ← (len _).sb_push_add (f.map p i)]
  exact add_le_add le_rfl ((len _).sb_mono inf_le_right)

theorem smaller : Under s (size (fun i => (f.map p i).push (U i))) (size U) :=
  ⟨fun _ => 0, tendsto_const_nhds, fun i => by rw [add_zero]; exact (len _).sb_push_le ..⟩

end

theorem up (h : Level s p a b) (k : Level s p b d) : Level s p a d := by
  have t := Tendsto.add h k
  simp only [sub_add_sub_cancel, add_zero] at t
  exact t

theorem down (h : Level s p a b) : Level s p b a := by
  have t := Tendsto.neg h
  simp only [neg_sub, neg_zero] at t
  exact t

theorem level (h : Aboard s p) (n : f.Neutral s p) : Level s p a b := by
  have t := Tendsto.sub n.1 n.2
  rw [sub_self] at t
  refine t.congr (fun i => ?_)
  dsimp only
  rw [Tape.map, (h.furnished i).toGood.ν_ker, (p i).ν_coker, sub_sub_sub_cancel_right]

variable {P : Plate p} {r : Receipts M a} {t : Receipts M b}

structure Match (s : Station I) (P : Plate p) (f : Tape M a b) : Prop where
  neutral : f.Neutral s p
  send : f.Sends s P P
  fill : f.Fills s P P

theorem forward (c : CostsLength p) (n : f.Neutral s p) (pay : f.Sends s P P)
    (u : Receipts.Valid s.U r) (v : Receipts.Valid s.U t) :
    Under s (size (P.claim r)) (size (P.claim t)) :=
  (lesser c n).trans (under c (pay _ _ u v))

theorem backward (c : CostsLength p) (pay : Match s P f)
    (u : Receipts.Valid s.U r) (v : Receipts.Valid s.U t) :
    Under s (size (P.claim t)) (size (P.claim r)) :=
  (under c (pay.fill _ _ u v)).trans smaller

theorem descend {z : Batch M.N} {l : Tape M a d} {j : Tape M b z} {g : Tape M d z}
    (sq : ∀ᶠ i in s.U.f,
      M.fire i (f.val i) ≫ₐ M.fire i (j.val i) = M.fire i (l.val i) ≫ₐ M.fire i (g.val i))
    (ml : Match s P l) (mj : Match s P j) (pay : g.Sends s P P)
    {rd : Receipts M d} {rz : Receipts M z}
    (vd : Receipts.Valid s.U rd) (vz : Receipts.Valid s.U rz) :
    f.Sends s P P := by
  intro r t u v
  have sub := st (push (g.map p) (ml.send _ _ u vd))
    (st (pay _ _ vd vz) (mj.fill _ _ v vz))
  refine reflect mj.neutral.1 (Tendsto.congr' ?_ sub)
  filter_upwards [sq] with i e
  have k : f.map p i ≫ₐ j.map p i = l.map p i ≫ₐ g.map p i := by
    unfold Tape.map
    rw [← Bench.Eye.map_seq, e, Bench.Eye.map_seq]
  rw [← Mor.seq_push, ← k, Mor.seq_push]

variable {x y : Qty} {m : I → Marker}
variable {D C : I → Tokens}

theorem match_of (k : Aboard s p) (c : Cinder s x (coord y) m P)
    (ha : Spark s x (coord y) m a) (hb : Spark s x (coord y) m b) (f : Tape M a b)
    (hf : ∀ᶠ i in s.U.f, GildUp M i (f.val i)) : Match s P f := by
  obtain ⟨u, v⟩ := carry k.toAdjusted k.full c ha hb hf
  exact ⟨neutral k ha.toTwinkle hb.toTwinkle hf, u, v⟩

theorem return_hub (k : Aboard s p) (u : Ride s y m a D C) :
    ∃ f : Tape M (centered a C) (taller a D), ∀ᶠ i in s.U.f, GildUp M i (f.val i) := by
  exact s.U.eventually_exists.mp (u.gap.mono (fun i => from_center (k.wealth i)))

theorem return_top (k : Aboard s p) (f : Tape M a b)
    (u : Ride s y m a D C) (v : Ride s y m b D C)
    (d : ∀ᶠ i in s.U.f, 0 ≤ (D i).width) :
    ∃ (l : Tape M a (taller a D)) (j : Tape M b (taller b D))
        (g : Tape M (taller a D) (taller b D)),
      (∀ᶠ i in s.U.f, GildUp M i (l.val i)) ∧
      (∀ᶠ i in s.U.f, GildUp M i (j.val i)) ∧
      (∀ᶠ i in s.U.f, M.fire i (f.val i) ≫ₐ M.fire i (j.val i) =
        M.fire i (l.val i) ≫ₐ M.fire i (g.val i)) := by
  obtain ⟨q, w⟩ := s.U.eventually_exists.mp
    (((u.ready.and v.ready).and d).mono
      (fun i z => square (k.wealth i) (f.val i) z.1.1 z.1.2 z.2))
  exact ⟨fun i => (q i).1, fun i => (q i).2.1, fun i => (q i).2.2,
    w.mono fun _ z => z.1, w.mono fun _ z => z.2.1, w.mono fun _ z => z.2.2⟩

def Strict (s : Station I) (y : Qty) (m : I → Marker) (P : Plate p) : Prop :=
  ∀ {a b} (f : Tape M a b),
    Spark s y (coord y) m a → Spark s y (coord y) m b → f.Sends s P P

theorem fair [Bursary.LoanBank] (k : Aboard s p) (c : CostsLength p)
    (w : s.F.White y) (e : x ≤ y)
    (strict : Strict s y m P) (pay : Cinder s x (coord y) m P) :
    Fair s x (coord y) m P := by
  intro a b f ha hb
  -- We can get packets at the strict floor for this station.
  -- They also work at the loose floor, so benefit from both hypotheses.
  obtain ⟨D, C, u, v, d⟩ := reserve k.toAdjusted w ha hb
  have loose {q : Batch M.N} (h : Spark s y (coord y) m q) : Spark s x (coord y) m q :=
    ⟨h.toTwinkle, ha.white, h.le.mono fun _ z j => e.trans (z j), ha.upper, h.gate, h.spare⟩
  have vu := forms u.top.toTwinkle k.wealth
  have vv := forms v.top.toTwinkle k.wealth
  -- Pay forward by descending from the strict test.
  obtain ⟨l, j, g, hl, hj, sq⟩ := return_top k f u v d
  have ml := match_of k pay ha (loose u.top) l hl
  have mj := match_of k pay hb (loose v.top) j hj
  have send := descend sq ml mj (strict g u.top v.top) vu vv
  refine ⟨send, ?_⟩
  -- Now suppose f neutral.
  intro n r t vr vt
  obtain ⟨l', hl'⟩ := return_hub k u
  obtain ⟨j', hj'⟩ := return_hub k v
  have ml' := match_of k pay (loose u.hub) (loose u.top) l' hl'
  have mj' := match_of k pay (loose v.hub) (loose v.top) j' hj'
  have vu' := forms u.hub.toTwinkle k.wealth
  have vv' := forms v.hub.toTwinkle k.wealth
  -- At the common center we can go BACK by a half-iso.
  -- The half-iso must effectively be iso because of total lengths.
  obtain ⟨q, hq⟩ :
      ∃ q : Tape M (centered b C) (centered a C), ∀ᶠ i in s.U.f, HalfIso M i (q.val i) :=
    s.U.eventually_exists.mp (.of_forall fun _ => back)
  have lv := down (up (up (level k ml'.neutral) (down (level k ml.neutral)))
    (up (up (level k n) (level k mj.neutral)) (down (level k mj'.neutral))))
  have nq := lv.split (fun i => (k.furnished i).toGood) hq
  -- Bound priced length going back. Thus our forward inclusion
  -- costs negligible length.
  refine reverse c (send r t vr vt) ?_
  refine (forward c mj.neutral mj.send vt vv).trans ((backward c mj' vv' vv).trans ?_)
  refine (forward c nq (strict q v.hub u.hub) vv' vu').trans ?_
  refine (forward c ml'.neutral ml'.send vu' vu).trans ((backward c ml vr vu).trans ?_)
  exact lesser c n

theorem strict (k : Aboard s p) (sq : Squeeze s y y P P)
    {Q : Plate p} (h : Gleam s y (coord y) m P Q)
    {d : ℚ} : Strict {s with pad := d} y m Q := by
  have unpad {q : Batch M.N} (a : Spark {s with pad := d} y (coord y) m q) :
      Spark s y (coord y) m q :=
    ⟨⟨a.allowed, a.terms, a.slots, a.widths, a.positive, a.mass⟩,
     a.white, a.le, fun _ => Rat.cast_le.mpr (le_add_of_nonneg_right k.pad), a.gate, a.spare⟩
  intro a b f ha hb r t vr vt
  have l := through k.toAdjusted k.full h (unpad ha) vr
  have g := through k.toAdjusted k.full h (unpad hb) vt
  exact st (push (f.map p) l.2) (st (send k sq (unpad ha) (unpad hb) _ _ vr vt) g.1)

public theorem fairProof [Bursary.LoanBank] : FairLaw where
  fair k c w sq := fair k c w le_rfl (fun _ => send k sq) (earn k sq)
  fair_padded := by
    intro I M s p r x y m P Q _ k c w sq r' e h z
    exact fair (aboard_pad k r') c w e (strict k sq h) z

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

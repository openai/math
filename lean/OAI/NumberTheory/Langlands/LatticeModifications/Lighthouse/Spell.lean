module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Wizard
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chime

/-! Same-fee parity via bank-tight high/readout and the chime. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable [Serre.Available.{0}] {r : PIT.Station I} {Q : Ministry.Floor r h e}
  {paint : Worth.Paint S r}

open Filter _root_.Topology

omit [Serre.Available] in
private lemma via_valid (h : e.Valid) (d : Bool) {f} (hf : e.P.O.Valid f) :
    e.O.Valid (e.via d f) := by
  have q := h.usable.road d 0 0 (fun _ _ => ⟨le_rfl, le_rfl⟩)
  exact q.valid hf

omit [Serre.Available] in
private lemma raiseAudience {x} {b : Batch M.N} (a : Audience r x b)
    (hn : 0 ≤ r.pad) : Swarm r x b where
  white := a.1.white
  markers := a.1.markers
  allowed := a.1.allowed
  spare := a.1.spare
  width := by
    obtain ⟨y, t, k⟩ := a.1.width
    exact ⟨y, ⟨t.supports, t.current, t.le, fun c ε h =>
      (t.upper c ε h).mono fun _ e => e.trans (by gcongr)⟩, k⟩

variable (wealth : Wealth M) (B : Bank Q paint) (A : Aura Q paint) (S' : Q.Stable)
variable {x y : Qty} {b b' : Batch M.N}

include wealth B

private lemma high {c} (hc : Q.Sticks c)
    (a : Audience r x b) (a' : Audience r y b') (z : Tape M b b') :
    (wireMap r.U L z).push ((wheel r.U L).fuse.cut ((Q.screen c).claim (Office.forms M b))) ≤
      (wheel r.U L).fuse.cut ((Q.screen c).claim (Office.forms M b')) := by
  have t := raiseAudience a B.wind.pad
  have t' := raiseAudience a' B.wind.pad
  have h := B.wind.tight _ _ _ (hc _ _) t t' z
  rw [wireMap, ← Fuse.cut_push]
  exact (haze.cut_le r.U (bulbs L) _ _).mpr (h _ _ (t.forms wealth) (t'.forms wealth))

include A S'

private lemma earns (a : Audience r x b) (a' : Audience r y b')
    (d : Bool) {f} (hf : e.P.O.Valid f) (z : Tape M b b') :
    (chest Q d f x b).Earns (chest Q d f y b') z := by
  have u := high wealth B (S'.toll d hf) a a' z
  intro k
  cases k
  · exact u
  · have l := (A.live a d hf).stable
    have l' := (A.live a' d hf).stable
    rw [← l.low, ← l'.low, Cabin.tail, Cabin.tail,
        l.high, l'.high, ← Mor.seq_push, Dial.natural, Mor.seq_push]
    exact Mor.push_mono _ u

omit wealth B A S'

private abbrev panel (Q : Ministry.Floor r h e) (T : Clerk.Scope Ω)
    (d : Bool) (f : e.P.O.Fee) (j : ℚ) (b : Batch M.N) :
    Chest.Panel T L r.U b :=
  fun t m => (schedule Q T d f j t m).cut r.U b false

variable {d : Bool} {f : e.P.O.Fee} {j : ℚ}

include wealth A in
private lemma hooks (T : Clerk.Scope Ω) (a : Audience r x b)
    (hf : Fund Q paint d f x j) :
    (chest Q d f x b).Hooks (clock e) T j (panel Q T d f j b) := by
  obtain ⟨_, _, ht⟩ := (A.charged a hf T).deadlines
  exact ht.mono fun _ ht m => (ht m _ (a.1.forms wealth)).2.high

include wealth B S' in
private lemma covers (T : Clerk.Scope Ω) (a : Audience r x b) (a' : Audience r y b')
    (hf : e.P.O.Valid f) (pos : 0 < j) (z : Tape M b b') (k : T.R.Pick) :
    LongBridge.Covers T k
      (fun t => (wireMap r.U L z).push (panel Q T d f j b t (k t)))
      (fun t => panel Q T d f j b' t (k t)) := by
  have tie := S'.coupon (show 0 < (j : ℝ) by exact_mod_cast pos)
    _ (via_valid B.basic.eagle d hf)
  apply tendsto_const_nhds.congr'
  filter_upwards [(T.season.prodMk tendsto_const_nhds).eventually tie] with t ht
  have hr := high wealth B (ht (T.cell (k t))) a a' z
  rw [← @ENNReal.zero_div (ENNReal.ofReal (Worth.mass Ω (T.mask k t)))]
  exact congrArg (· / _) (((wheel r.U L).ν_eq_zero _).mpr ((Fog.le_iff_defect ..).mp hr)).symm

theorem spell [Chime] : Wizard where
  parity wealth ci B A S' := {
    earns := earns wealth B A S'
    natural T _ _ _ _ a a' _ _ _ hf pos u u' z m :=
      Chime.natural ci (clock_valid B.basic.eagle) pos
        (A.charged a u T).toReady (A.charged a' u' T).toReady
        (hooks wealth A T a u) (hooks wealth A T a' u')
        (earns wealth B A S' a a' _ hf z)
        (covers wealth B S' T a a' hf pos z)
        m
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

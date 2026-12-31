module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Glass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Accumulation
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.End

/-! Explicit main-representation trajectory and comparison at a qualified stop. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open ArithmeticShtukas

open Tori Pulse Matrix
local notation "sc" => GeneralLinearGroup.scalar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
local notation "R" => FrameC p

variable (L : S.Ledger J) (T : l.Stop J) (d d' : S.Dial)
variable (z : S.Leg → (FrameC p)ˣ)

/-- Endpoint in split frame coordinates. -/
def tip := endpoint l.perm (L.c T) z (L.D T)

def tone (u : ℝ) : S.Main → Rˣ := fun a =>
  Coil.main d' (Sum.elim z (fun _ => 1)) u * L.nonscalar T FF z (L.tip T z) d' u a

def receipt := S.absAdele (L.shifted T.x) (L.adjust d) d'.mainScale

def track : Traj p S.Main where
  Λ := Period.fromAdele (L.receipt T d d')
  M u := Fr.rat (S.Wp p (L.shifted T.x)) * l.stripes (L.tone T d' z u)

structure Calibrated (p : Nat.Primes) : Prop extends Coherent p where
  played : betaU p = β p
  FF_beta (n : ℤ) : (FF ^ n) (Coil.beta p).z = β p n
  red_beta : red (Coil.beta p).z = Witt.Laurent.pu p _

variable {L T d d' z}
variable {j : ℝ} {B : Finset Nat.Primes}

lemma qualified_note [DiagLaw]
    (h : L.OK B) (hat : L.At T d d')
    (hc : Calibrated p) (hz : ∀ i, z i = β p (T.k i))
    (hf : (L.bands d j).Forward (clocks T.x)) (u : ℝ) :
    ((L.book d j).sheet T.x).fold (Digit.logP p) (S.colorPerm l.theta) (betaU p) u =
      L.tone T d' z (u+j) * (fun _ => (Coil.pTag p).z ^ turns T d) := by
  have he : L.tip T z = L.endRecut T FF (Coil.beta p).z := by
    have : z = Tori.turn FF (fun _ => (Coil.beta p).z) T.k := by
      funext i
      exact (hz i).trans (hc.FF_beta _).symm
    rw [this]
    exact endpoint_actual l.perm h.zero (Coil.beta p).z hc.red_beta T.k
  funext a
  rw [hc.played, exact_fold h hat hc.toCoherent j hf FF hc.FF_beta
    (Sum.elim z (fun _ => 1)) hz, Pi.mul_apply, tone, he]
  exact (mul_assoc ..).trans (mul_comm _ _)

lemma stripes_cash (l : S.Scope p) (k : ℤ) :
    l.stripes (fun _ => (Coil.pTag p).z ^ k) =
      Fr.rat (sc _ (pwr p k)) := by
  rw [l.stripes_const, Fr.rat, GeneralLinearGroup.map_scalar, pwr, map_zpow]
  rw [map_zpow, ←map_zpow]
  congr 2
  ext
  simp [Coil.pTag, Tag.z]

open Period PlaceTower

theorem qualified [DiagLaw] [ReflexLaws] [LensAPI]
    (h : L.OK B) (hat : L.At T d d')
    (hw : S.IsW S.W) (hp : p ∉ B) (hpr : S.Pristine p)
    (P : PlaceTower) (hl : l.τ = P.cast S.split l.v)
    (hc : Calibrated p) (hz : ∀ i, z i = β p (T.k i))
    (hf : (L.bands d j).Forward (clocks T.x)) :
    let s := (L.book d j).scene T.x
    Traj.Fully ⟨s.Λ, s.path P l.v⟩ ((L.track T d d' z).shift j) 1 := by
  intro s
  obtain ⟨q,y,hy,he⟩ := account hat j
  let w := S.Wp p (L.shifted T.x)
  have hg : Same ((fromAdele (L.receipt T d d')).fin p.val) w := by
    change Same (GeneralLinearGroup.map (Adele.padic p.val) (S.absAdele _ _ _)) _
    rw [S.absWp _ hw]
    simpa only [mul_one] using hpr.shear.mul_left w
  let X := P.lens S.split l.v (hpr.unram l.v)
  apply Post.fully hy he w hg _ _ (fun u => l.stripes (L.tone T d' z (u+j))) rfl rfl
  · intro u
    let note := ((L.book d j).sheet T.x).fold (Digit.logP p) (S.colorPerm l.theta) (betaU p) u
    let g := s.Λ.fin p.val
    change Pulse.twist (S.lines.eye P l.v) g note = _
    rw [Scope.Bf_eye X hl]
    have et : Pulse.twist l.Bf g note = l.stripes note * Fr.rat g := by
      rw [l.stripes_eq, mul_assoc]
      rfl
    rw [et, show note = _ from qualified_note h hat hc hz hf u, map_mul, stripes_cash,
      mul_assoc, ←map_mul]
    rfl
  · intro u
    exact Scope.Wf_stripes_comm X hl hw _ (h.shifted_diag hp _) _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

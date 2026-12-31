module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Baton.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.JetW
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

@[expose] public section
noncomputable section

/-!
# Exact relay and path travel

Equality of paths up to integral change of initial basis exactly
means all primary edge pairs exist; the terminal component then
records the effect on the clutch.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open AG
open Step.Edge (src dst)

variable {p n : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {E : Type}
  {P : Profile n E} {l m k : ℕ∞}

namespace Baton
open _root_.OAI.NumberTheory.Langlands.Witt
open Gauge (trunc)

variable [ZeroCast A p] [PerfectRing A p]
variable {x y z : P.VertexData (WittVector p A)}
  {g h : GaugeW p n E A} {a b : P.Baton p A}

abbrev emit : GaugeW p n E A →* Gauge n E (Ghost p A) :=
  Gauge.map (algebraMap _ _)

def AuxOK (x y : P.VertexData (WittVector p A)) : Prop :=
  ∀ j, ∃ u : (P.step (.inr j)).Edge (p : WittVector p A),
    pass (x.before (.inr j)) (y.before (.inr j)) 1 = src u

def Arrives (x y : P.VertexData (WittVector p A)) (g : GaugeW p n E A)
    (j : P.Vertex) (v : GaugeW p n E A) : Prop :=
  y.walker j * emit v = emit g * x.walker j

private lemma arrives_succ {i : P.Leg} {v} (e : Arrives x y g i.castSucc v) (w) :
    Arrives x y g i.succ w ↔
      (pass (x.before (.inl i)) (y.before (.inl i)) v,w) ∈
        (P.word.get i).edge (p : WittVector p A) := by
  rw [Arrives,y.walker_succ,x.walker_succ,← mul_assoc, ← mul_assoc, ← e]
  refine Iff.trans ?_ (Step.across_iff_diag_map (s := P.word.get i) (t := (p : WittVector p A))
    (x := pass _ _ v) (y := w) (Ghost.witt_injective p A) (z := Lat.power p A 1)
    (by simp)).symm
  simp only [pass,map_mul,map_inv,emit,mul_assoc,mul_right_inj,inv_mul_eq_iff_eq_mul]
  exact eq_comm

omit [ZeroCast A p] [PerfectRing A p] in
lemma exact_iff :
    Sends ⊤ x y g a ↔
      (∀ i, pass (x.before i) (y.before i) (a.atPanel g i) = src (a.edge i)) ∧
      pass x.last y.last (a.atV g (Fin.last _)) = a.close := by
  rw [sends_iff]
  simp only [trunc_top_inj.eq_iff]

namespace Sends

lemma arrives (s : Sends ⊤ x y g a) (j) : Arrives x y g j (a.atV g j) := by
  induction j using Fin.induction with
  | zero => rw [Arrives, y.walker_zero,x.walker_zero, one_mul,mul_one]; rfl
  | succ i ih =>
    have he := (exact_iff.mp s).1 (.inl i)
    rw [atPanel] at he
    rw [arrives_succ ih,he]
    exact (a.edge (.inl i)).property

lemma finisher (s : Sends ⊤ x y g a) :
    emit g * x.finisher = y.finisher * emit a.close := by
  rw [x.finisher_eq,y.finisher_eq,← mul_assoc,←s.arrives,←(exact_iff.mp s).2,pass]
  simp only [emit,map_mul,map_inv,mul_assoc,mul_inv_cancel_left]

lemma path (s : Sends ⊤ x y g a) : x.steps.gauge (emit g) = y.steps := by
  have e (i : P.Vertex) : (x.steps.gauge (emit g)).v i = y.steps.v i := by
    rw [Chain.gauge_v,x.steps_v,y.steps_v,← Lats.ofFrame_mul]
    exact ((Lats.ofFrame_eq_iff ..).mpr ⟨_,s.arrives i⟩).symm
  refine Path.ext fun j => ?_
  by_cases hj : j < P.word.length + 1
  · exact e ⟨j,hj⟩
  · rw [Path.v_last _ j (by omega),Path.v_last _ j (by omega)]
    simpa [Path.v_last] using e (Fin.last _)

omit [ZeroCast A p] [PerfectRing A p] in
lemma aux (s : Sends ⊤ x y g a) : AuxOK x y :=
  fun j => ⟨_,(exact_iff.mp s).1 (.inr j)⟩

end Sends

lemma sends_of_path (e : x.steps.gauge (emit g) = y.steps) (aux : AuxOK x y) :
    ∃ a, Sends ⊤ x y g a := by
  simp only [exact_iff]
  refine generate g (Arrives x y g)
    (fun i v u => pass (x.before i) (y.before i) v = src u)
    (fun v w => pass x.last y.last v = w) ?_ ?_ aux (fun _ _ => ⟨_,rfl⟩)
  · simp [Arrives]
  · intro i v hv
    have he : (x.steps.gauge (emit g)).v i.succ = y.steps.v i.succ := by rw [e]
    rw [Chain.gauge_v,x.steps_v,y.steps_v,← Lats.ofFrame_mul] at he
    obtain ⟨w,hw⟩ := (Lats.ofFrame_eq_iff ..).mp he.symm
    exact ⟨⟨_,(arrives_succ hv w).mp hw⟩,rfl,hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Baton

/-!
# Auxiliary lamps and their raw fibers
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape
namespace Far
variable {n : ℕ} {k : Type} [CommRing k] {A : CommAlgCat.{0} k}

lemma dimmer_eq_iff (g h : MatUnit (n+1) A) :
    dimmer g = dimmer h ↔ ∀ j, j ≠ 0 → (h⁻¹*g).val 0 j = 0 := by
  have e : dimmer g = dimmer h ↔ LinearMap.ker (readout g) ≤ LinearMap.ker (readout h) := by
    unfold dimmer
    erw [Grass.Point.mk.injEq,heq_iff_eq]
    exact ⟨fun h => (congrArg QuotientPoint.kernel h.2).le, fun h => ⟨rfl,kernel_ext h⟩⟩
  let f := (Finsupp.linearEquivFunOnFinite ..).trans (MatUnit.aut g⁻¹)
  have r (x) : readout h x = MatUnit.aut (h⁻¹*g) (f x) 0 := by
    simp only [f,LinearEquiv.trans_apply,← LinearEquiv.mul_apply, ← map_mul,
      mul_inv_cancel_right]; rfl
  rw [e]
  constructor
  · intro t j hj
    obtain ⟨x,hx⟩ := f.surjective (Pi.single j 1)
    have z : f x 0 = 0 := by rw [hx, Pi.single_eq_of_ne hj.symm]
    have q : readout h x = 0 := t (show x ∈ LinearMap.ker _ from z)
    rw [r,hx,MatUnit.aut_apply,Matrix.mulVec_single,MulOpposite.op_one,one_smul] at q
    exact q
  · intro t x hx
    change readout h x = 0
    rw [r,MatUnit.aut_apply]
    change (∑ j, (h⁻¹*g).val 0 j * f x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · rw [hj,show f x 0 = 0 from hx,mul_zero]
    · rw [t _ hj,zero_mul]

variable {p : ℕ} [Fact p.Prime] [ZeroCast A p] [PerfectRing A p]

private lemma dvd (x : WittVector p A) :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← pow_one (p : WittVector p A), ← JetRing.of_eq_zero_iff_dvd,
    ← map_zero JetRing.of, JetRing.of_eq_iff]
  simp

open Profile
open Step.Edge (src)

lemma dimmer_edge (s : Step (n+1) Unit)
    (high : ∀ i, s.High s.factor i ↔ i = 0)
    (x y : Gauge (n+1) Unit (WittVector p A)) :
    dimmer (MatUnit.map WittVector.constantCoeff (x ())) =
      dimmer (MatUnit.map WittVector.constantCoeff (y ())) ↔
      ∃ u : s.Edge (p : WittVector p A), Baton.pass x y 1 = src u := by
  rw [dimmer_eq_iff, ←map_inv, ←map_mul, Baton.pass, mul_one]
  change (∀ j, j ≠ 0 → (Gauge.matrix (y⁻¹*x) s.factor 0 j).coeff 0 = 0) ↔ _
  simp_rw [← dvd, eq_comm (a := y⁻¹*x)]
  rw [Step.Edge.exists_src_iff]
  constructor
  · rintro h ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    obtain rfl : i = 0 := (high i).mp hi
    exact h j ((high j).not.mp hj)
  · intro h j hj
    exact h (⟨0,(high _).mpr rfl⟩,⟨j,(high _).not.mpr hj⟩)

end Far

open Profile Baton

variable {R : Roster} (S : Shape R) {A : R.Alg} [PerfectRing A R.p]

lemma lamps_iff (x y : S.Matrices (WittVector R.p A)) :
    (∀ j, S.lamp j x = S.lamp j y) ↔ ∀ i, AuxOK (x i) (y i) := by
  rw [Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← (perfection.proj_bijective R.p).1.eq_iff, proj_lamp, proj_lamp]
  exact Far.dimmer_edge ((S.profile i).step (.inr j)) (fun r => by
    change (()=() ∧ r.val < 1) ↔ r = 0
    rw [Fin.ext_iff]; simp) _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

/-!
# Alignment of full matrices

Criterion for transport through the trimmed quotient. Initial and final
transports are kept independent for now; final to precision `m`.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape
open Profile Baton
open Gauge (trunc)

variable {R : Roster} {S : Shape R} {A B : R.Alg} {l m : ℕ∞}
  [PerfectRing A R.p] [PerfectRing B R.p]

abbrev Guides (R : Roster) (A : R.Alg) := R.I → GaugeW R.p R.n R.E A

abbrev WMat (S : Shape R) (A : R.Alg) := S.Matrices (WittVector R.p A)

abbrev Team (S : Shape R) (A : R.Alg) :=
  (i : R.I) → (S.profile i).Baton R.p A

structure Aligned (m : ℕ∞) (x y : S.WMat A) (g h : Guides R A) : Prop where
  path : ∀ i, (x i).steps.gauge (emit (g i)) = (y i).steps
  clutch : ∀ i, isoJet.pt m (Lats.std _ _ _ A) (emit (g i) * (x i).finisher) =
                 isoJet.pt m (Lats.std _ _ _ A) ((y i).finisher * emit (h i))
  lamp : ∀ j, S.lamp j x = S.lamp j y

structure Aligns (m : ℕ∞) (x y : S.WMat A) (g h : Guides R A)
    (a : S.Team A) : Prop where
  sends : ∀ i, Sends ⊤ (x i) (y i) (g i) (a i)
  final : ∀ i, trunc m (a i).close = trunc m (h i)

variable {x y : S.WMat A} {g h : Guides R A} {a : S.Team A}

lemma Aligns.aligned (e : Aligns m x y g h a) : Aligned m x y g h where
  path i := (e.sends i).path
  clutch i := by
    rw [(e.sends i).finisher]
    exact (isoJet.pt_mul_witt_eq _).mpr (e.final i)
  lamp := (S.lamps_iff x y).mpr fun i => (e.sends i).aux

lemma Aligned.exists (e : Aligned m x y g h) : ∃ a, Aligns m x y g h a := by
  choose a ha using fun i => sends_of_path (e.path i) ((S.lamps_iff x y).mp e.lamp i)
  refine ⟨a,ha,fun i => (isoJet.pt_mul_witt_eq (y i).finisher).mp ?_⟩
  rw [←(ha i).finisher]
  exact e.clutch i

lemma reach_eq (x y : S.WMat A) (i : R.I) :
    (x i).reach R.σ m = (y i).reach R.σ m ↔
    (x i).steps = (y i).steps ∧
    isoJet.pt m (Lats.std _ _ _ A) (x i).finisher =
      isoJet.pt m (Lats.std _ _ _ A) (y i).finisher := by
  unfold VertexData.reach
  erw [returnLeg.Point.mk.injEq,Chain.pt_bijective.injective.eq_iff,and_iff_right rfl]

private lemma track_iff :
    S.track m x = S.track m y ↔
      (∀ i, (x i).reach R.σ m = (y i).reach R.σ m) ∧
      (∀ j, S.lamp j x = S.lamp j y) := by
  unfold track
  erw [Subtype.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,and_iff_left rfl]
  exact and_congr (funext_iff ..) (funext_iff ..)

lemma aligned_one : Aligned m x y 1 1 ↔ S.track m x = S.track m y := by
  rw [track_iff]
  simp only [reach_eq, forall_and]
  constructor
  · intro e
    exact ⟨⟨by simpa using e.path,by simpa using e.clutch⟩,e.lamp⟩
  · rintro ⟨⟨hp,hc⟩,hl⟩
    exact ⟨by simpa,by simpa,hl⟩

lemma length_margin (S : Shape R) (i : R.I) :
    2 * (S.profile i).word.length + 1 ≤ S.buffer :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.le_sup
    (f:= fun j => (S.profile j).word.length) (Finset.mem_univ i))) _

lemma loss_le (S : Shape R) (m : ℕ∞) (i : R.I) :
    m + 1 + (S.profile i).word.length ≤ S.throttle m := by
  rw [add_assoc, throttle]
  have : 1 + (S.profile i).word.length ≤ S.buffer := by
    have := S.length_margin i
    omega
  apply add_le_add_right
  exact_mod_cast this

lemma track_eq (hl : S.throttle m ≤ l)
    (e : Matrices.map (JetRing.of (l:=l)) x = Matrices.map JetRing.of y) :
    S.track m x = S.track m y := by
  choose a ha he using fun i => sends_near (x:=x i) (y:=y i) (congrFun e i)
    ((S.loss_le _ i).trans hl)
  exact aligned_one.mp (Aligns.aligned (a:=a) ⟨ha,fun i => by rw [he,Pi.one_apply,map_one]⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

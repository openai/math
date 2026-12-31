module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.Low.VatCore
import OAI.NumberTheory.Langlands.WireSys.UL.TailAmp
import OAI.NumberTheory.Langlands.ULPlan.RawFam.EchoUL
import OAI.NumberTheory.Langlands.ULPlan.Tau
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Length.H

/-!
# The ambient tail

Limit along a tail ultrafilter of passive windows with the corresponding
spectator adjoined. Build through windows and their cylinders by bounded-length
sequences, then amplify by installation along tails.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac

namespace VatTail

open CategoryTheory.Langlands

open Filter ULPlan
open scoped Topology

namespace Raw

/-! Descend cylinders to limits on fixed wires via Batch shifts. -/

variable {N : Ac.{0}} [Tensor N] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {P : ULPlan U C} [P.FiniteMass] [Serre.Available.{0}]
  (R : P.RawFam N) (a : ∀ i, Porthole (R.cell i))
  (r : N → ℝ) (hr : ∀ i X, (a i).rank X = r X)
  (hP : P.Transfers (fun i => len (C i)) (len P.cat))

@[instance_reducible] def right (Y : N) : P.RawFam N where
  cell i := (tRight Y).seq (R.cell i)
  ok X := R.ok (X ⊗ₒ Y)

omit [P.FiniteMass] [Serre.Available] in
include hr in
theorem scale (Y) (i) {X} (p : Sb (R.cell i X)) :
    (len _).sb ((a i).cyl Y p) = (len _).sb p * r Y :=
  (hr i Y) ▸ (a i).sz p Y

def shift (Y) : R.Shift (right R Y) :=
  .ofLen hP tendsto_const_nhds (fun i => (a i).ten.cylWireHom Y) (scale R a r hr Y)

variable {X : N}

def cyl (Y : N) (p : Sb (R.lim X)) : Sb (R.lim (X ⊗ₒ Y)) :=
  (shift R a r hr hP Y).act p

theorem cyl_sub (Y) (p : ∀ i, Sb (R.cell i X)) :
    cyl R a r hr hP Y (P.sub (R.lim X) p) = P.sub (R.lim (X ⊗ₒ Y))
      (fun i => (a i).cyl Y (p i)) :=
  (shift R a r hr hP Y).act_sub X p

omit [Tensor N] [∀ i, Measured (C i)] [P.FiniteMass] in
theorem map {Y} (f : Mor X Y) :
    R.lim.map f = P.map (R.lim X) (R.lim Y) (fun i => (R.cell i).map f) := rfl

-- As for Batch.echo (which uses spooled wires).
def ten : TensorPP R.lim.pp.toRawPP where
  cyl Y {_} := cyl R a r hr hP Y
  cyl_top Y := (shift R a r hr hP Y).sendLim.app_top
  cyl_bot Y := (shift R a r hr hP Y).sendLim.app_bot
  cyl_sup Y := (shift R a r hr hP Y).sendLim.app_sup
  cyl_inf Y := (shift R a r hr hP Y).sendLim.app_inf
  cyl_map Y := (shift R a r hr hP Y).sendLim.app_map
  cyl_pre Y := (shift R a r hr hP Y).sendLim.app_pre
  cyl_nat {X Y Z} f p := by
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
    change (R.lim.map (X ◁ₐ f)).push _ ≤ _
    rw [cyl_sub, cyl_sub, map, ← P.sub_push]
    exact P.sub_mono _ fun i => (a i).ten.cyl_nat f (p i)
  cyl_assoc {X} p Y Z := by
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
    change (R.lim.map (tAssoc X Y Z).hom).push _ = _
    rw [cyl_sub, cyl_sub, cyl_sub, map, ← P.sub_push]
    exact P.sub_congr _ fun i => (a i).ten.cyl_assoc (p i) Y Z
  cyl_unit {X} p := by
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
    change (R.lim.map (tRUnit X).hom).push _ = _
    rw [cyl_sub, map, ← P.sub_push]
    exact P.sub_congr _ fun i => (a i).ten.cyl_unit (p i)

theorem size (p : Sb (R.lim X)) (Y) :
    (len _).sb ((ten R a r hr hP).cylSb Y p) = (len _).sb p * r Y := by
  obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
  change (len _).sb (cyl R a r hr hP Y _) = _
  rw [cyl_sub]
  exact RawFam.Shift.len_formula (T := right R Y) hP tendsto_const_nhds
    (fun i => (a i).ten.cylWireHom Y) (scale R a r hr Y) X p

end Raw

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}
variable {F : TFun N (FB C)} {K : PackOn B N}
variable {X Y : N} {d c : ℝ}

variable [Serre.Available.{0}] (h : K.Small (rank F))

def ul (B : ChartBook S) : UFrame B.Chart :=
  ⟨Ultrafilter.of B.tails⟩

abbrev plan (B : ChartBook S) (C : Ac.{0}) [Abel C] [Measured C] :=
  (ul B).ranked (fun _ => C)

attribute [local instance] ULPlan.constTauDepth
local notation "P" => plan B C
local notation "R" i:max X:max => F (K.bat i ⊗ₒ X)

omit [Serre.Available] in
include h in
theorem size (i) (d) (X) : len C (win d (R i X)) = max d 0 * rank F X := by
  refine (len_eval F d (K.bat i ⊗ₒ X)).trans ?_
  rw [(isRank F).tensor, h i, one_mul]

@[instance_reducible]
def fam (d : ℝ) : (P).RawFam N where
  cell i := (tLeft (K.bat i)).seq (eval F d).toAF
  ok X := ⟨_, Eventually.of_forall fun i => (size h i d X).le⟩

@[instance_reducible] def wires : Wires N (P).cat where
  rank := rank F
  eval d := (fam h d).lim
  down le X := (P).map _ _ fun i => down (R i X) le
  down_refl d X := by
    rw [← (P).map_aid]
    exact (P).map_congr _ _ fun _ => down_rfl _
  down_seq l k X := by
    rw [← (P).map_seq]
    exact (P).map_congr _ _ fun _ => down_trans ..
  down_nat le _ _ f := by
    rw [Raw.map, Raw.map, ← (P).map_seq, ← (P).map_seq]
    exact (P).map_congr _ _ fun i =>
      (down_nat (F.map (K.bat i ◁ₐ f)) le).symm
  down_epic le X := by
    rw [Mor.epic_iff_range, ← (P).sub_range, ← (P).sub_top]
    exact (P).sub_congr _ fun _ => (epic_down _ _).range
  down_ker {d c} le X := by
    have eq : tau c ((fam h d).lim X) =
        (P).map _ _ (fun i => tau c (win d (R i X))) := rfl
    rw [← tau_range, eq, ← (P).sub_ker, ← (P).sub_range]
    exact (P).sub_congr _ fun _ => (exact_tau_down _ _).range.symm
  len_eval d X := tendsto_nhds_unique ((ul B).ranked_transfers _ _)
    (tendsto_const_nhds.congr fun i => (size h i d X).symm)
  balanced := (len _).balanced_of_tau

omit [Serre.Available] in
include h in
theorem small (hd : 0 < d) : K.Small (port F hd).sys.mass := by
  intro i
  rw [Porthole.mass_eq, port_rank, h]

@[instance_reducible]
def here (hd : 0 < d) (i) : Porthole ((fam h d).cell i) :=
  (port F hd).leftSpectator _ (small h hd i)

omit [Serre.Available] in
theorem rate (hd : 0 < d) (i) (X) : (here h hd i).rank X = rank F X := by
  change len C (win d (R i X)) / d = _
  rw [size h, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']

@[instance_reducible] def pot : Pot F where
  D := (P).cat
  raw := wires h
  ranked := rfl
  ten hd := Raw.ten (fam h _) _ _ (rate h hd) ((ul B).ranked_transfers _)
  size hd := Raw.size (fam h _) _ _ (rate h hd) ((ul B).ranked_transfers _)

def batch (hd : 0 < d) :
    WireSys.UL (ul B) (fun i => (here h hd i).sys) ((pot h).tap hd).sys :=
  (fam h d).echoUL (here h hd) ((pot h).tap hd)
    ((fam h d).keepsSize _ _ ((ul B).ranked_transfers _))
    (fun _ Y p => Raw.cyl_sub (fam h _) _ _ (rate h hd) ((ul B).ranked_transfers _) Y p)

theorem amp (hd : 0 < d) :
    ∃ A : (port F hd).sys.Amplifier K ((pot h).tap hd).sys,
      ∀ j {X} (p : Sb (win d (R j X))) (q : ∀ i, Sb (win d (R i X))),
        (∀ᶠ i in (ul B).f, ∀ s, q i = K.put (port F hd).sys s p) →
          A.close j p = (P).sub ((fam h d).lim X) q := by
  have t : Tendsto id (ul B).f B.tails := tendsto_id'.mpr (Ultrafilter.of_le _)
  obtain ⟨A, -, ha⟩ := (batch h hd).tail_amp (small h hd) t (fun _ => .id _)
  exact ⟨A, ha⟩

@[instance_reducible] def kettle : Kettle F K where
  toPot := pot h
  amp hd := (amp h hd).choose

/-- A family which agrees with installation after the given chart. -/
def Tail (hd : 0 < d) (j) (p : Sb (win d (R j X))) (q : ∀ i, Sb (win d (R i X))) : Prop :=
  ∀ {k i} (s : B.Split k j i), q i = implant F K hd s p

omit [Serre.Available] in
theorem tail (hd : 0 < d) (j) (p : Sb (win d (R j X))) : ∃ q, Tail hd j p q := by
  classical
  refine ⟨fun i => if e : B.loc j ≤ B.loc i then K.put (port F hd).sys e p else ⊥, ?_⟩
  intro k i s
  dsimp only
  rw [dite_eq_left s.right_le]
  exact K.put_eq (port F hd).sys s _

theorem close (hd : 0 < d) (j) (p : Sb (win d (R j X))) {q} (e : Tail hd j p q) :
    (kettle h).close hd j p = (P).sub ((fam h d).lim X) q :=
  (amp h hd).choose_spec j p q
    (Eventually.of_forall fun _ s => e ((B.exists_prefix s).choose_spec))

omit [Serre.Available] in
theorem tail_tg (hd : 0 < d) (j) (s) (X : N) :
    Tail hd j (tg F (tLeft (K.bat j)) d s X)
      (fun i => tg F (tLeft (K.bat i)) d s X) := by
  have e i :
      lcyl F hd (K.bat i) (tg F (.id N) d s X) = tg F (tLeft (K.bat i)) d s X :=
    lcyl_tg ..
  intro _ _ g
  dsimp only
  rw [← e, ← e]
  exact (K.install_lcyl (port F hd).sys g _).symm

omit [Serre.Available] in
theorem implant_push (hd : 0 < d) {i j k} (s : B.Split k j i) (p : Sb (win d (R j X))) :
    implant F K hd s p =
      ((win d).map (F.map (K.prepend s X).hom)).push (lcyl F hd (K.bat k) p) :=
  rfl

omit [Serre.Available] in
theorem Tail.push {hd : 0 < d} {j} {p : Sb (win d (R j X))} {q} (e : Tail hd j p q)
    (hc : 0 < c) (le : c ≤ d) :
    Tail hc j ((down _ le).push p) (fun i => (down _ le).push (q i)) := by
  intro k i s
  dsimp only
  rw [e s, implant_push, implant_push, lcyl_push F hd hc, ← Mor.seq_push,
    ← Mor.seq_push, down_nat]

omit [Serre.Available] in
theorem implant_pull (hd : 0 < d) {i j k} (s : B.Split k j i) (p : Sb (win d (R j X))) :
    implant F K hd s p =
      ((win d).map (F.map (K.prepend s X).inv)).pull (lcyl F hd (K.bat k) p) :=
  ((eval F d).iso _).push_eq_pull _

omit [Serre.Available] in
theorem Tail.pull {hc : 0 < c} {j} {p : Sb (win c (R j X))} {q} (e : Tail hc j p q)
    (hd : 0 < d) (le : c ≤ d) :
    Tail hd j ((down _ le).pull p) (fun i => (down _ le).pull (q i)) := by
  intro k i s
  dsimp only
  rw [e s, implant_pull, implant_pull, lcyl_pull F hd hc, ← Mor.seq_pull,
    ← Mor.seq_pull, down_nat]

include h in
/-- Ambient through amplifier from passive packed data. -/
public theorem ambient : Nonempty (Basin F K) :=
  ⟨{ toKettle := kettle h
     close_tg hd i s X := by
       rw [close h hd i _ (tail_tg hd i s X)]
       exact (fam h _).sub_graphSb X X (fun _ => tau s _)
     close_push hc le i X p := by
       obtain ⟨q, e⟩ := tail (hc.trans_le le) i p
       rw [close h _ i p e, close h _ i _ (e.push hc le)]
       exact (P).sub_push ((fam h _).lim X) ((fam h _).lim X) (fun _ => down _ le) q
     close_pull hc le i X p := by
       obtain ⟨q, e⟩ := tail hc i p
       rw [close h _ i p e, close h _ i _ (e.pull (hc.trans_le le) le)]
       exact (P).sub_pull ((fam h _).lim X) ((fam h _).lim X) (fun _ => down _ le) q }⟩

end VatTail
end OAI.NumberTheory.Langlands.Low

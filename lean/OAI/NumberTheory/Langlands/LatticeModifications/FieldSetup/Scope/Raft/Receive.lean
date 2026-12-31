module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Terminal

/-!
# Receive: pointwise soundness guarantees a path

Input seam data over a curve. We know exterior estimates
point by point; we need a global solution to carry through
as a meromorphic path. Crucially, for the Lang equation
we can cater to the pointwise losses and _then_ use the
maximum principle for meromorphic poles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Gale Wall _root_.OAI.NumberTheory.Langlands.Witt
open Rig (Band voice)

section
variable {n : ℕ} {E T A B : Type} [NormedCommRing A] [NormedCommRing B]
    {x y : Gauge n E A} {b : ℝ}
    (f : T → A →+* B) (h : ∀ u c, (∀ t, ‖f t u‖ ≤ c) → ‖u‖ ≤ c)
include h

open Gauge

lemma pole_all (p : ∀ t, Pole (map (f t) x) b) : Pole x b :=
  ⟨fun e i j => h _ _ fun t => (p t).1 e i j, fun e i j => h _ _ fun t => by
    have q := (p t).2
    rw [← map_inv] at q
    exact q e i j⟩

lemma clean_all (p : ∀ t, Clean (map (f t) x) b) : Clean x b := by
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, pole_all f h (fun t => (p t).pole)⟩
  · apply h
    intro t
    rw [RingHom.map_det]
    exact (p t).balanced.1 e
  · apply h
    intro t
    rw [RingHom.map_det]
    have q := (p t).balanced.2
    rw [← map_inv] at q
    exact q e

lemma agrees_all (p : ∀ t, Agrees (map (f t) x) (map (f t) y) b) :
    Agrees x y b := by
  constructor
  · intro e i j; apply h; intro t
    rw [Pi.sub_apply, Matrix.sub_apply, map_sub]
    exact (p t).1 e i j
  · intro e i j; apply h; intro t
    rw [Pi.sub_apply, Matrix.sub_apply, map_sub]
    have q := (p t).2
    rw [← map_inv, ← map_inv] at q
    exact q e i j

lemma beat_all (p : ∀ t, Beat (map (f t) x) (map (f t) y) b) : Beat x y b :=
  ⟨pole_all f h (fun t => by rw [map_mul, map_inv]; exact (p t).pole),
   agrees_all f h (fun t => by rw [map_one, map_mul, map_inv]; exact (p t).small)⟩

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Raft} {z : S.Timbre p} {X : Sheet p}

open scoped AtSea

lemma mf_bound (u : (Band l X).MF) (c : ℝ)
    (h : ∀ t, ‖(voice l X t).mf u‖ ≤ c) : ‖u‖ ≤ c :=
  norm_le_of_merEval h

lemma wb_bound (u : (Band l X).WB) (c : ℝ)
    (h : ∀ t, ‖(voice l X t).wb u‖ ≤ c) : ‖u‖ ≤ c := by
  rw [← MF.norm_ofWB u]
  apply mf_bound
  intro t
  change ‖(voice l X t).mf (algebraMap (Band l X).WB (Band l X).MF u)‖ ≤ _
  rw [Osc.Hom.mf_algebraMap]
  exact (MF.norm_ofWB _).trans_le (h t)

variable {k : l.Tack} {g : Gauge S.n Unit (Band l X).WB} {G : Rows l (Band l X).WB}
    {u : a.Jibs (Band l X).WB} {s M : ℝ}

local notation "Q" => Band l X
local notation "Sea" => l.field.osc
local notation "ev" => voice l X

lemma yard_map (t : X.Pt) (i) :
    Gauge.map (ev t).wb (a.yard Q u i) =
    a.yard Sea (a.jibs (ev t).wb u) i := Step.map_upper ..

lemma Trim.all {J : Rows l (Q).MF} {b} (pos : 0 ≤ b)
    (atPts : ∀ t, a.Trim Sea (rows (ev t).wb G) (a.jibs (ev t).wb u)
      (rows (ev t).mf J) b) : a.Trim Q G u J b where
  pos := pos
  lines r := clean_all _ mf_bound (fun t => (atPts t).lines r)
  seams r := clean_all _ wb_bound (fun t => (atPts t).seams r)
  yard i := clean_all _ wb_bound (fun t => by rw [yard_map]; exact (atPts t).yard i)

theorem receive [MatchAPI] {n} (d : a.Hull n) {b}
    (hs : 0 < s) (pos : 0 ≤ M) (budget : 4 * (k.fieldSize * M) ≤ b)
    (clear : Clear z (s + 2*(k.fieldSize * M)))
    (L : X.Pt → ℝ) (le : ∀ t, L t ≤ M)
    (atPts : ∀ t, a.Sound z Sea k (Gauge.map (ev t).wb g)
      (rows (ev t).wb G) (a.jibs (ev t).wb u) s (L t)) :
    ∃ x : (a.scene z).Path X.A, x.Harbor b n ∧ x.tune.Size b ∧
      ∀ t, a.Echo k (Gauge.map (ev t).wb g)
          (rows (ev t).wb G) (a.jibs (ev t).wb u) s (x.strings t ()) ∧
        a.Moored n (x.strings t ()) ∧
        (L t = 0 → (x.evalTune t).Size 0) := by
  have signal : a.Near Q k g (a.spun z Q G (a.pilot Q k g)) s := by
    intro r
    refine beat_all _ mf_bound (fun t => ?_)
    rw [pilot_map, spun_map]
    have eq : rows (ev t).mf (a.pilot Q k g) =
        a.pilot Sea k (Gauge.map (ev t).wb g) := funext (fun _ => pilot_map ..)
    rw [eq]
    exact (atPts t).signal hs r
  obtain ⟨J, spin, near⟩ := spin_solve hs signal
  change a.Near Q k g J s at near
  have cape : Cape Q g M :=
    ⟨pos, clean_all _ wb_bound (fun t => (atPts t).coat.mono (le t))⟩
  have bpos : 0 ≤ b := le_trans (by positivity) budget
  have trim : a.Trim Q G u J b :=
    Trim.all bpos fun t => (atPts t).trim (Near.map _ near (ev t))
      (le_trans (by gcongr; exact le _) budget)
  have grip := cape.mastEnd _ _ hs clear near
  obtain ⟨x, hx, hsize, pairs⟩ := path spin trim (d.dock grip bpos (trim.post ..))
  refine ⟨x, hx, hsize, ?_⟩
  intro t
  have nt := Near.map _ near (ev t)
  have e : a.Echo k _ _ _ s (x.strings t ()) :=
    ⟨_, spin.map _, nt, (pairs t).1⟩
  refine ⟨e, e.moored d (atPts t).toCape hs (atPts t).clear, fun h => ?_⟩
  exact (pairs t).2 ((atPts t).trim nt (by simp [h]))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns
public import OAI.NumberTheory.Langlands.LatticeModifications.Portion
public import OAI.NumberTheory.Langlands.LatticeModifications.BeatLat
public import OAI.NumberTheory.Langlands.LatticeModifications.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dock.DockCons
public import OAI.NumberTheory.Langlands.LatticeModifications.PathDegree

/-!
# Palm: a uniform dock criterion

A terminal meromorphic frame in small left error of
`p^r g p^(c-r)` docks when `g` is meromorphic integral
(i.e., over WB); in the field case we get degree and
boundedness of any actual match, and full control of
reduction on factors where the two exponents agree.

Shift c back toward r by steps. At r it's just
`p^r` up to small left error and a gauge on the right.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Escape.Palm
open Classical Tori Wall _root_.OAI.NumberTheory.Langlands.Witt

variable {n : ℕ} {E A : Type} [CommRing A]

def increment (s : Step n E) : Cochar n E := fun e j =>
  if e = s.factor ∧ j.val < s.rank then (if s.down then 1 else -1) else 0

def nest (t : Aˣ) (c : Cochar n E) : Gauge n E A := dg (powv t c)

lemma nest_zero (t : Aˣ) : nest (n := n) (E := E) t 0 = 1 := by simp [nest]

lemma nest_map {B : Type} [CommRing B] (f : A →+* B) (t : Aˣ) (c : Cochar n E) :
    Gauge.map f (nest t c) = nest (Units.map f.toMonoidHom t) c := by
  simp [nest, map_dg, vmap_powv]

lemma nest_add (t : Aˣ) (c r : Cochar n E) :
    nest t (c + r) = nest t c * nest t r := by simp [nest, powv_add]

lemma nest_step (t : Aˣ) (c : Cochar n E) (s : Step n E) :
    nest t (c + increment s) = nest t c * s.diag t := by
  rw [nest_add]
  congr 1
  funext e; apply Units.ext
  change (_ : Matrix _ _ _) = Gauge.matrix (s.diag t) e
  rw [nest, dg_apply, s.matrix_diag]
  congr 1
  funext j; simp [increment, powv]; split_ifs <;> simp

private lemma induction [Finite E] (P : Cochar n E → Prop) (r : Cochar n E)
    (base : P r)
    (step : ∀ c (s : Step n E), c s.factor ≠ r s.factor → P (c + increment s) → P c)
    (c : Cochar n E) : P c := by
  let := Fintype.ofFinite E
  suffices ∀ k, k ≤ n → ∀ d, (∀ e (i : Fin n), k ≤ i.val → d e i = r e i) → P d from
    this _ le_rfl _ (by intros; omega)
  intro k
  induction k with
  | zero =>
    intro _ d h
    exact (show d = r from funext fun e => funext fun i => h e i (Nat.zero_le _)) ▸ base
  | succ k ih =>
    intro hk d
    let i : Fin n := ⟨k, hk⟩
    let cost (d : Cochar n E) := ∑ e, (d e i - r e i).natAbs
    induction d using (measure cost).wf.induction with
    | _ d recHyp =>
      intro h
      by_cases he : ∀ e, d e i = r e i
      · refine ih (by omega) d fun e j hj => ?_
        rcases hj.eq_or_lt with hv | hv
        · exact (show i = j from Fin.ext hv) ▸ he e
        · exact h e j hv
      push Not at he
      obtain ⟨e, ne⟩ := he
      let s : Step n E := ⟨e, decide (d e i < r e i), k+1, by omega, hk⟩
      refine step d s (fun eq => ne (congrFun eq i)) (recHyp _ ?_ ?_)
      · have lt : ((d+increment s) e i - r e i).natAbs < (d e i - r e i).natAbs := by
          have ik : i.val < k+1 := Nat.lt_succ_self k
          simpa only [Pi.add_apply, increment, s, ik, and_self, ite_true, decide_eq_true_eq] using
            (show (d e i + (if d e i < r e i then 1 else -1) - r e i).natAbs < _ by split <;> omega)
        change cost (d+increment s) < cost d
        unfold cost
        refine Finset.sum_lt_sum ?_ ⟨e, Finset.mem_univ e, lt⟩
        intro f _
        by_cases ef : f = e
        · exact ef ▸ lt.le
        · simp [increment, s, ef]
      · intro f j hj
        simp [increment, s, not_lt.mpr hj, h f j hj]

variable {G : Ground} {F : FieldOver G}

abbrev feather (Q : Osc F) := Tag.residual G.p Q.B

variable {Q : Osc F}

lemma tag_eq : Q.tag (Tag.residual ..) = feather Q := Tag.map_residual ..

abbrev crown (Q : Osc F) (c : Cochar n E) := nest (feather Q).merZ c

abbrev leaves (F : FieldOver G) (c : Cochar n E) :=
  Coset.mk F.W (nest (feather F.osc).z c)

lemma leaves_mer (c : Cochar n E) :
    (leaves F c).toMer = Coset.mk _ (crown F.osc c) := by
  rw [leaves, Coset.toMer_mk, nest_map, Tag.of_z]

def Grip (Q : Osc F) (r c : Cochar n E) (x : Gauge n E Q.MF) : Prop :=
  ∃ (g : Gauge n E Q.WB) (t : ℝ), 0 < t ∧
    (crown Q r * Gauge.map (algebraMap Q.WB Q.MF) g * crown Q (c-r)).Beat x t

lemma Grip.step {r c : Cochar n E} {x : Gauge n E Q.MF} (h : Grip Q r c x)
    (s : Step n E) :
    Grip Q r (c+increment s) (x * s.diag (feather Q).merZ) := by
  obtain ⟨g, t, pos, b⟩ := h
  refine ⟨g, t, pos, ?_⟩
  unfold crown
  rw [show c + increment s - r = c - r + increment s by abel, nest_step, ← mul_assoc]
  exact b.mul_right _

lemma Grip.base {r : Cochar n E} {x : Gauge n E Q.MF} (h : Grip Q r r x) :
    ∃ (y : Gauge n E Q.MF) (t : ℝ), 0 < t ∧ (crown Q r).Beat y t ∧
      Coset.mk Q.WB y = Coset.mk _ x := by
  obtain ⟨g, t, p, b⟩ := h
  simp [crown, nest_zero] at b
  refine ⟨_, t, p, ?_, Coset.mk_mul_map x (g⁻¹)⟩
  simpa using b.mul_right ((Gauge.map (algebraMap Q.WB Q.MF) g)⁻¹)

lemma dock (F : FieldOver G) [Finite E] (r c : Cochar n E) :
    ∃ N, ∀ {Q : Osc F} {x b}, Grip Q r c x → 0 ≤ b → x.Clean b →
      Dock.Ready (Coset.mk Q.WB x) b N := by
  induction c using induction (r := r) with
  | base =>
    refine ⟨0, ?_⟩
    intro Q x b h pos _
    obtain ⟨y, _, _, beat, eq⟩ := h.base
    have crown0 : (crown Q r).Pole 0 := by
      simpa only [nest_map, Tag.of_z] using Gauge.pole_mf_of (nest (feather Q).z r)
    obtain ⟨z, rfl⟩ := (Gauge.mf_pole_zero_iff y).mp (beat.bound crown0)
    exact ⟨Dock.nil z, eq, fun i => (Dock.pole_nil z i).mono pos, le_rfl⟩
  | step c s _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N+1, ?_⟩
    intro Q x b h pos clean
    refine Dock.Ready.cons (s := s) (t := Tag.residual ..) ?_ clean.balanced clean.pole
    rw [tag_eq]
    exact ih (h.step _) pos (by simpa using clean.mul (Gauge.clean_diag ..))

lemma leaves_change (c : Cochar n E) (s : Step n E) :
    s.Modifies (feather F.osc).z (leaves F c) (leaves F (c + increment s)) := by
  rw [leaves, leaves, Step.modifies_mk, nest_step]; exact ⟨1, by simp⟩

lemma off {x y : Coset n E F.W F.Frame} {s : Step n E} {t : Tag G.p F.K}
    (h : s.Modifies t.z x y) {e} (ne : e ≠ s.factor) :
    x.red.portion e = y.red.portion e := by
  simp [Coset.red, Coset.portion_map, h.portion_off ne]

lemma shore (F : FieldOver G) [Finite E] [MatchAPI] (r c : Cochar n E) :
    ∃ m, ∀ {x} {X : Coset n E F.W F.Frame},
      Grip F.osc r c x → X.toMer = Coset.mk _ x →
      X.Bounded m ∧
      X.red.degreeAt = (leaves F c).red.degreeAt ∧
      ∀ e, c e = r e → X.red.portion e = (leaves F c).red.portion e := by
  induction c using induction (r := r) with
  | base =>
    obtain ⟨m, hm⟩ := (leaves F r).exists_bounded
    refine ⟨m, ?_⟩
    intro x X g matchX
    obtain ⟨_, _, pos, b, e⟩ := g.base
    have h := Coset.beat_close (leaves_mer _).symm (e.trans matchX.symm) b
    exact ⟨(h.bounded_iff pos).mp hm, by rw [← h.red pos], fun _ _ => by rw [← h.red pos]⟩
  | step c s ne ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m+1, ?_⟩
    intro x X g matchX
    have rise : s.Modifies (feather F.osc).merZ X.toMer
        (Coset.mk _ (x * s.diag (feather F.osc).merZ)) := by
      rw [matchX, Step.modifies_mk]; exact ⟨1, by simp⟩
    obtain ⟨Y, matchY, h⟩ := MatchAPI.step s _ X rise
    obtain ⟨by', deg, eq⟩ := ih (g.step s) matchY
    refine ⟨h.rev.bounded by', ?_, ?_⟩
    · funext e
      rw [h.rev.shift_degreeAt, (leaves_change c s).rev.shift_degreeAt, deg]
    · intro e er
      have ns : e ≠ s.factor := fun e => ne (e ▸ er)
      rw [off h ns, off (leaves_change c s) ns]
      refine eq _ (by funext j; simp [increment, ns, er])

end Escape.Palm
end OAI.NumberTheory.Langlands.LatticeModifications

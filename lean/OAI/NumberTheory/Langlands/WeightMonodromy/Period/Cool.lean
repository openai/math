module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.BridgeLoom

/-!
# Cool transfer

Steady experiment is grading; the final transfers use flights.
Here flow and testing act on the button probes without heat.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix _root_.Filter

set_option backward.isDefEq.respectTransparency.types false in
private lemma button_eq (C : Canvas) (k : C.Tags) {R : Type} [Ring R] :
    C.button (R := R) k = inc (cell k) := by
  ext
  simp [inc, cell, Matrix.one_apply]

namespace Bay

variable {r : Run} {b : Bay r}

namespace Outing

variable (o : b.Outing)

abbrev broad := o.q.broad b.W₁
abbrev narrow := o.q.narrow b.W₁

abbrev up : WidthDiv UFrame.omega o.broad.width o.src.width := o.q.up b.W₁ o.m
abbrev mid : WidthDiv UFrame.omega o.src.width o.tgt.width := o.q.mid b.W₁ o.m
abbrev down : WidthDiv UFrame.omega o.tgt.width o.narrow.width := o.q.down b.W₁ o.m

private lemma long {w v : ℕ → PosReal} {D : WidthDiv UFrame.omega w v}
    (h : Tendsto D.n UFrame.omega.f atTop) : D.Long :=
  tendsto_atTop.mpr fun n =>
    (h.eventually (eventually_ge_atTop ⟨n+1, by omega⟩)).mono fun _ hi => (Nat.le_succ _).trans hi

lemma up_long : o.up.Long := long (o.q.up_top ..)
lemma down_long : o.down.Long := long (o.q.down_top ..)

private lemma k_le (i) : o.q.k i ≤ r.J i := by
  unfold Jump.k
  cases o.q.phase
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact le_rfl

lemma broad_resident (x) : b.Resident o.broad.width (o.ship x) := by
  apply b.resident_primary
  refine ⟨fun i => (o.q.le i).trans (o.k_le i), ?_⟩
  intro i
  cases o.q.phase <;> exact nofun

lemma narrow_resident : b.Resident o.narrow.width o.target := by
  apply b.resident_primary
  refine ⟨o.k_le, ?_⟩
  intro i
  change _ → o.q.k i = _
  unfold Jump.k
  cases o.q.phase
  · exact nofun
  · intro; rfl

end Outing

namespace Story

variable {g : b.Story} {F : b.Fleet}

section

variable (o : b.Outing) (H : Harness r b.Mark) (g : b.Story)

abbrev broadLoom (x) := g.loom o.broad (o.ship x) H (o.p.palette (o.p.point x))
abbrev narrowLoom := g.loom o.narrow o.target H (o.p.palette o.p.c)

variable [CutRepAPI] {g}

lemma Star.up (st : g.Star F.R F.K) {o : b.Outing} (T : o.Flight) (c) :
    Loom.Moves (Loom.GradeRel b.S o.up) (fun _ => g.broadLoom o H (T.thread c))
      (g.fromLoom T H c) :=
  st.grade o.p (o.broad_resident _) (o.resident _) o.up ..

lemma Star.down (st : g.Star F.R F.K) :
    Loom.Moves (Loom.GradeRel b.S o.down) (fun _ => g.toLoom o H)
      (g.narrowLoom o H) :=
  st.grade o.p o.target_resident o.narrow_resident o.down ..

end

variable [CutRepAPI] [Loom.StepAPI]

theorem Star.steady (st : g.Star F.R F.K) (hs : g.Sound) (p : Portal r)
    (q : Phase) (θ : r.Ship) (hθ : r.Docked q.narrow θ)
    (H : Harness r b.Mark) (G : r.Palette) (k x) :
    pairing x ((g.triptych.stage q.broad).probe θ H G (r.C.button k)) ≤
      pairing (g.triptych.fall q x) ((g.triptych.stage q.narrow).probe θ H G (r.C.button k)) := by
  simp_rw [button_eq]
  exact hs.pairing_le q x ((Loom.StepAPI.grade (st.grade p (b.resident_primary hθ.broad)
    (b.resident_primary hθ) (b.major q) H G)).basis (cell k))

private theorem cool (st : g.Star F.R F.K) (hs : g.Sound) (o : b.Outing)
    (H : Harness r b.Mark) (k x)
    (h : ∀ z, 0 ≤ pairing x ((g.broadLoom o H z).probe (r.C.button k))) :
    0 ≤ pairing (g.fall o.q.phase x) ((g.narrowLoom o H).probe (r.C.button k)) := by
  simp_rw [button_eq] at h ⊢
  obtain ⟨T, -, hm⟩ := st.fly o _ (st.half o false)
  have hu c := (Loom.StepAPI.grade (st.up H T c)).basis (cell k)
  have hd := (Loom.StepAPI.grade (st.down o H)).basis (cell k)
  have hf := (Loom.StepAPI.flow (hm H)).basis (cell k)
  unfold Loom.GradeRel at hu hd
  unfold Loom.FlowRel at hf
  refine le_trans ?_ (hs.test_le ..)
  refine le_trans ?_ (hd.test_le (o.up.thenDo o.mid) _ _)
  exact hf.le_test o.mid _ o.up_long (fun c => (h _).trans ((hu c).le_test x))

theorem Star.finish (st : g.Star F.R F.K) (hs : g.Sound) (p : Portals r) (hp : p.Valid)
    (m : r.Mast) (H : Harness r b.Mark) (k x)
    (h : ∀ z, 0 ≤ pairing x (g.triptych.second.probe (p.pens.fShip m k z) H (p.pens.f k z)
      (r.C.button k))) :
    0 ≤ pairing (g.triptych.fall .finish x)
      (g.triptych.third.probe (p.pens.fShip' m) H (p.pens.f' k) (r.C.button k)) := by
  let o : b.Outing := ⟨_, p.f k, hp.f k, m, 0⟩
  have he : p.pens.fShip' m = o.target := by
    change r.board _ _ p.aim = _
    rw [← hp.aim k]
    rfl
  rw [he]
  exact cool st hs o H k x h

end Story
end Bay
end OAI.NumberTheory.Langlands.WeightMonodromy.Period

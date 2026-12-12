module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Family
import OAI.NumberTheory.Transcendence.Geo.Resolution.Start
import OAI.NumberTheory.Transcendence.Geo.Resolution.Bounded

/-!
# Solving arbitrary valid families

Final induction on dimension minus codimension.
To start with a bounded problem, use compactness to
choose a uniform sufficiently high jet level.
The jet ideals then give a global permissible center;
over it the family becomes bounded.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

private lemma RegularSys.start {p : Sys X m} (reg : RegularSys x p)
    (h : Neat (p x).H) (r : ℕ) :
    Spread x (fun y => (p y).start r) :=
  reg.space.jet h reg.ideal (p x).le r

private lemma RegularSys.ready {p : Sys X m} (reg : RegularSys x p)
    (h : Neat (p x).H) {r : ℕ} (hr : (p x).Ready r) :
    ∀ᶠ y in 𝓝 x, (p y).Ready r := by
  rcases hr with e|e
  · exact ((reg.start h r).eventually_eq reg.space e).mono fun _ => Or.inl
  · exact ((reg.start h r).eventually_eq Spread.top e).mono fun _ => Or.inr

namespace Family

variable {L : Family X m}

private lemma Valid.ready (v : L.Valid F c) :
    ∃ r, (m:ℕ) ≤ r ∧ ∀ x p, L.has x p → p.Ready r := by
  let P (r : ℕ) (x : X.X) := ∀ p, L.has x p → p.Ready (max r m)
  have mono : Monotone P := fun _ _ le _ h p hp =>
    (h p hp).mono (v.fit hp).neat (max_le_max le le_rfl)
  have localize (x : X.X) : ∃ r, ∀ᶠ y in 𝓝 x, P r y := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have h := (v.fit nh.here).neat
    obtain ⟨r,hr⟩ := Problem.exists_ready h
    refine ⟨r, ?_⟩
    filter_upwards [nh,reg.ready h (hr.mono h (le_max_left r (m:ℕ)))] with y hy hry
    exact fun _ hq =>
      (hry.transfer (v.fit hy) (v.fit hq) (v.similar hy hq) (le_max_right ..)).1
  obtain ⟨r,hr⟩ := compact_directed isCompact_univ P mono.directed_le
    (fun x _ => localize x)
  exact ⟨_,le_max_right ..,fun x => hr x trivial⟩

private lemma goal_step (ind : Goal k d (c+1)) : Goal k d c := by
  intro X m F L gentle dim v hm
  obtain ⟨r,large,h⟩ := v.ready
  obtain ⟨Y,s,ok,_,e⟩ := v.step (gentle := gentle) (fun _ p => p.start r) F
    (fun x p _ hp hq =>
      ((h x p hp).transfer (v.fit hp) (v.fit hq) (v.similar hp hq) large).2)
    (fun _ _ hp reg => reg.start (v.fit hp).neat _)
    (fun x p hp => ⟨(h x p hp).center (v.fit hp), (h x p hp).permit (v.fit hp).neat⟩)
  refine .step s ok (solve_bounded (w := 0) (r := r) ind hm (s.dim dim) (v.after ok) ?_)
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).start_bound (v.fit hp) (s.cross y) (e y p hp)

private lemma goal_high (high : d < c) : Goal k d c := by
  intro X m F L gentle dim v _
  exact .finish (fun x _ hp bad => not_le_of_gt high
    (((v.fit hp).clean.le_dim bad.1.proper).trans (dim x)))

private lemma goal_ind (t : ℕ) (high : d < c + t) : Goal k d c := by
  induction t generalizing c with
  | zero => exact goal_high high
  | succ t ih => exact goal_step (ih (by omega))

theorem Valid.solved (v : L.Valid F c) (hm : gentle → m = 1) :
    L.Solved gentle :=
  let ⟨d,dim⟩ := X.exists_dim
  goal_ind (d+1) (by omega) dim v hm

end Family

end OAI.NumberTheory.Transcendence.Resolution

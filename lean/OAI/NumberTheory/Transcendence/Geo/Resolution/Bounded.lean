module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Simple
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Strip
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Companion

/-!
# Solving a family of bounded problems

We finish the inductions for a bounded family, assuming the
result for higher codimension.

* Main induction on the bound r, solving companions
  (a simple family) to lower the bound.
* At the stopping bound we strip heavy strata until
  there are none. The family then becomes simple.
  Stripping terminates: if no hot strata at threshold t+1,
  one can strip hotspots at threshold t without creating
  new ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {w : ℕ → ℕ} {t r : ℕ} {T : Finset ℕ}

def Bounded (L : Family X m) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Bound (X.border x) F c w r

def Cold (L : Family X m) (F : Finset ℕ) (w : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ x p, L.has x p → ∀ T, ¬ p.Hot (X.border x) F w t T

lemma Valid.stratum (v : L.Valid F c) (b : L.Bounded F c w r)
    (heavy : Heavy m F w T) (labels : T ⊆ X.labels) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = F ∪ T ∧
      ∀ y p, L.has (s.f y) p →
        p.stratum (X.border (s.f y)) T = (s.move y).C := by
  exact v.step (fun x p => p.stratum (X.border x) T) _
    (fun x p q hp hq =>
      (b x p hp).stratum_eq heavy labels (v.similar hp hq) (b x q hq))
    (fun _ _ _ h => h.space.sup (Spread.zone T))
    (fun x p hp => ⟨(b x p hp).stratum_center heavy labels,
      (b x p hp).stratum_permit heavy labels⟩)

private lemma cool
    (hm : gentle → m = 1)
    (cont : ∀ {X : Scene k} {L : Family X m} {w}, X.DimLE d → L.Valid F c →
      L.Bounded F c w (stop gentle) → L.Cold F w t → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w (t+1))
    (pool : Finset (Finset ℕ))
    (contains : ∀ x p, L.has x p → ∀ T, p.Hot (X.border x) F w t T → T ∈ pool) :
    L.Solved gentle := by
  induction pool using Finset.strongInductionOn generalizing X w with
  | _ pool ih =>
    by_cases done : L.Cold F w t
    · exact cont dim v b done
    unfold Cold at done
    push Not at done
    obtain ⟨x,p,hp,hex⟩ := done
    obtain ⟨T,hT,card,lt⟩ := Problem.Hot.select (b x p hp).null hex (cold x p hp)
    obtain ⟨Y,s,ok,a,e⟩ := v.stratum (gentle := gentle) b hT.heavy hT.labels
    have cr (y) : Cross (X.border (s.f y)) (Y.border y) (s.move y) (F ∪ T) :=
      a ▸ s.cross y
    refine .step s ok (ih _ (Finset.erase_ssubset (contains x p hp T hT))
      (w := reweight w X.n (F ∪ T) m 0) (s.dim dim) (v.after ok) ?_ ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).strip hT.heavy (fun hg => card (hm hg)) (cr y) (e y p hp)
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      exact cold _ p hp R
        (Problem.Hot.of_strip (cr y) (e y p hp) (lt.trans (Nat.lt_succ_self _)) hr).1
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      obtain ⟨hr',ne⟩ := Problem.Hot.of_strip (cr y) (e y p hp) lt hr
      exact Finset.mem_erase.mpr ⟨ne,contains _ p hp R hr'⟩

private lemma cold_finish (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w t) : L.Solved gentle := by
  induction t generalizing X w with
  | zero =>
    exact solve_simple ind dim v hm
      (fun x p hp => (b x p hp).simple_terminal (cold x p hp))
  | succ _ ih =>
    exact cool hm ih dim v b cold X.labels.powerset
      (fun _ _ _ _ h => Finset.mem_powerset.mpr h.labels)

lemma solve_stop (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w (stop gentle)) : L.Solved gentle :=
  cold_finish (t := X.labels.sup w + 1) ind hm dim v b
    (fun _ _ _ _ h => Nat.not_succ_le_self _ h.bound)

def companion (L : Family X m) (w : ℕ → ℕ) (r : ℕ+) : Family X (m*r) where
  has x q := ∃ p, L.has x p ∧ p.companion (X.border x) w r = q

section
variable {a : ℕ+}

lemma Valid.companion (v : L.Valid F c) (b : L.Bounded F c w a) :
    (L.companion w a).Valid F c where
  labels := v.labels
  fit := by rintro x _ ⟨_,hp,rfl⟩; exact v.fit hp
  similar := by
    rintro x _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (b x p hp).similar_companion (b x q hq) (v.similar hp hq)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have mon : Spread x (fun y => (X.border y).mon w) :=
      Spread.prod X.labels (fun i y => (X.border y).wall i ^ w i)
        (fun i => (Spread.wall i).pow _)
    refine ⟨fun y => (p y).companion (X.border y) w a, ?_, reg.space,
      reg.space.sup ((reg.ideal.pow a).sup ((reg.ideal.quot mon).pow m))⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,rfl⟩

lemma simple_companion (b : L.Bounded F c w a) : (L.companion w a).Simple := by
  rintro x _ ⟨p,hp,rfl⟩
  exact (b x p hp).simple_companion

lemma Solved.of_companion {K : Family X (m*a)} (solve : K.Solved False)
    (hr : gentle → 2 ≤ (a:ℕ)) (ha : r+1 = (a:ℕ))
    (cont : ∀ {X : Scene k} {L : Family X m} {w},
      X.DimLE d → L.Valid F c → L.Bounded F c w r → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w a)
    (rel : ∀ x p, L.has x p → K.has x (p.companion (X.border x) w a)) :
    L.Solved gentle := by
  induction solve generalizing w with
  | finish done =>
    exact cont dim v (fun x p hp => (b x p hp).lower ha (done x _ (rel x p hp)))
  | @step X Y K s ok _ ih =>
    have ok' : L.Allows gentle s :=
      fun x p hp => (b x p hp).permit_of_companion hr (s.center x).neat
        (ok _ _ (rel x p hp))
    refine .step s ok' (ih (w := reweight w X.n s.A m a)
      (s.dim dim) (v.after ok') ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).turn_of_companion (s.cross y) (ok.accept (rel _ p hp))
    · rintro y _ ⟨p,hp,rfl⟩
      exact ⟨_, rel _ p hp, (b _ p hp).turn_companion (s.cross y)
        (ok.accept (rel _ p hp))⟩

end

lemma Bounded.mono (b : L.Bounded F c w r) (le : r ≤ t) : L.Bounded F c w t :=
  fun x p hp => (b x p hp).mono le

lemma solve_bounded (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w r) : L.Solved gentle := by
  induction r generalizing X w with
  | zero => exact solve_stop ind hm dim v (b.mono (Nat.zero_le _))
  | succ r ih =>
    by_cases low : r+1 ≤ stop gentle
    · exact solve_stop ind hm dim v (b.mono low)
    let a : ℕ+ := ⟨r+1, Nat.succ_pos r⟩
    change L.Bounded F c w a at b
    have hr (hg : gentle) : 2 ≤ (a:ℕ) := by
      rw [stop_one hg] at low
      exact not_le.mp low
    have solv := solve_simple ind dim (v.companion b) False.elim (simple_companion b)
    exact Solved.of_companion solv hr rfl ih dim v b (fun _ p hp => ⟨p,hp,rfl⟩)

end Family

end OAI.NumberTheory.Transcendence.Resolution

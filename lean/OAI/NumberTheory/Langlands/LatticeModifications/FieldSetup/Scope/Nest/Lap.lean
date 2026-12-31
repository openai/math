module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.BlockSpin

/-!
# Full turns preserve Nest brightness
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest

open Tori Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

-- from TailActive.Turnout (there private)
private lemma map_steps {n : ℕ} {E : Type} {w : List (Step n E)}
    {m : E → ℕ} (h : Step.Balanced m w)
    (θ : Equiv.Perm E) (inv : ∀ e, m (θ e) = m e) :
    Step.Balanced m (w.map (Step.map θ)) := by
  refine ⟨?_,?_⟩
  · intro _ hs
    obtain ⟨a,ht,rfl⟩ := List.mem_map.mp hs
    exact h.rank a ht
  intro _ s ok
  have inj : Function.Injective (Step.map (n := n) θ) := by
    intro _ _ e
    have ed := congrArg Step.down e
    have er := congrArg Step.rank e
    exact Step.ext (θ.injective (congrArg Step.factor e)) ed er
  have step : (s.map θ.symm).map θ = s :=
    Step.ext (θ.apply_symm_apply _) rfl rfl
  rw [← step, List.count_map_of_injective _ _ inj, h.count (s.map θ.symm) ok]
  exact (inv _).symm


def permute (a : l.Rig) (θ : Equiv.Perm S.Emb)
    (h : ∀ e, a.copies (θ e) = a.copies e) : l.Rig where
  shape := {
    a.shape with
    step := fun i => (a.shape.step i).map θ
    rank_one := fun i => a.shape.rank_one i
  }
  side := a.side
  active := a.active
  copies := a.copies
  valid _ := ⟨a.grouped, fun d => by
    change Step.Balanced _ ((a.arr.part _ d).map (Step.map θ ∘ a.arr.step))
    rw [← List.map_map]
    exact map_steps (a.blocks d) θ h, a.pos, a.invariant⟩

variable {a b : l.Rig}

structure Parking (a b : l.Rig) (k : S.Leg → ℤ) (n : ℕ) : Prop where
  active : b.active = a.active
  spin {x y} (h : turned k x = y) :
    ∃ e : a.String x ≃ b.String y, Quake.Spin n e ∧
      ∀ B, e (a.cm B x) = b.cm B y

lemma park
    (h : b.active = a.active)
    (o : b.shape.order b.side = a.shape.order a.side)
    (step : ∀ i, b.shape.step i = (a.shape.step i).map l.perm) :
    Parking a b 1 ((a.shape.order a.side).length + 1) where
  active := h
  spin {x y} tag := by
    let w := a.shape.order a.side
    have e : Quake.notches w = 1 := funext fun i => ite_eq_left (a.shape.mem _ i)
    obtain ⟨f,s,u⟩ := Quake.spin_block (q := a.cue x) (s := a.side)
      (r := b.cue y) (t := b.side) (v := []) (w := w)
      rfl (o.trans (List.append_nil _).symm)
      (fun i => (step i).trans (ite_eq_left (a.shape.mem _ i)).symm)
      (by rw [e]; exact tag.symm)
    rw [e] at u
    have d : disp a.c l.perm 1 = 0 := by
      simpa [disp] using a.blocks.sum_eta
    refine ⟨f,s,fun B => ?_⟩
    have fit : l.Fits b.shape (b.shape.etc a.active) 0 := h ▸ b.fits
    refine (u.carry ?_ a.fits fit B (QuotientGroup.mk 1)).trans ?_
    · change 0 = 0 + disp a.c _ 1
      rw [d, zero_add]
    revert fit
    rw [← h]
    intro _
    rfl

lemma Parking.symm {k n} (p : Parking a b k n) : Parking b a (-k) n where
  active := p.active.symm
  spin {x y} tag := by
    obtain ⟨f,s,c⟩ := p.spin (x := y) (y := x)
      (by rw [← tag, ← turned_add, neg_add_cancel, turned_zero])
    exact ⟨f.symm, s.symm, fun B => f.symm_apply_eq.mpr (c B).symm⟩

variable {t : l.Nest} {z : S.Timbre p}

lemma shine {k : S.Leg → ℤ} (h : ∀ a : l.Rig, ∃ b n, Parking a b k n)
    (s : t.Shines (turned k z)) : t.Shines z := by
  obtain ⟨r,β,full,leg,aux⟩ := s
  obtain ⟨b,n,p⟩ := h r.rig
  choose e spin cm using fun x => p.spin (x := turned r.k x)
    (y := turned (r.k+k) x) (turned_add _ _ _).symm
  let u : t.Spinner := {
    ready := r.ready
    rig := b
    k := r.k+k
    n := r.n+n
    e := fun x => (r.e x).trans (e x)
    spin := fun x => (r.spin x).trans (spin x)
    cm := fun x B d => (congrArg (e x) (r.cm x B d)).trans (cm x B)
  }
  refine ⟨u,β,?_⟩
  change (b.cue (turned (r.k+k) z)).Lit b.active β
  rw [add_comm, turned_add, p.active]
  exact ⟨full, leg, aux⟩

lemma step (a : l.Rig) : ∃ b n, Parking a b 1 n :=
  ⟨permute a _ a.invariant, _, park rfl rfl (fun _ => rfl)⟩

lemma back (a : l.Rig) : ∃ b n, Parking a b (-1) n := by
  have h : ∀ e, a.copies (l.perm.symm e) = a.copies e := by
    intro e
    rw [← a.invariant (l.perm.symm _), Equiv.apply_symm_apply]
  exact ⟨permute a _ h, _, Parking.symm (park rfl rfl fun _ =>
    Step.ext (l.perm.apply_symm_apply _).symm rfl rfl)⟩

public lemma Shines.lap (k : ℤ) (s : t.Shines (turned (fun _ => k) z)) :
    t.Shines z := by
  induction k using Int.induction_on with
  | zero => simpa only [turned_zero] using (show t.Shines (turned 0 z) from s)
  | succ k ih =>
    apply ih
    apply shine step
    rw [← turned_add]
    exact s
  | pred k ih =>
    apply ih
    apply shine back
    rw [← turned_add]
    exact s

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest

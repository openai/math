module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.BlockSpin

/-!
# Nest spinner by rotating a balanced pair into alignment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

open Classical Tori

namespace Nest

variable {l : S.Scope p} {t : l.Nest} {m : S.Emb → ℕ}

structure TailActive (t : l.Nest) (m : S.Emb → ℕ) : Prop where
  blocks : (t.shape.arr false).Blocks t.active m
  order : t.shape.order false = (t.shape.arr false).part t.active false ++
    (t.shape.arr false).part t.active true
  pos : ∀ e, 0 < m e
  inv : ∀ e, m (l.perm e) = m e
  disp : t.D = -Step.blockMu S.n m

namespace TailActive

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

variable (h : t.TailActive m)

lemma ready (h : t.TailActive m) : t.Ready := by
  apply t.ready
  rw [GoodD, show ∑ i, t.c i = 0 from h.blocks.sum_eta,
      add_zero, h.disp, map_neg, Step.shift_blockMu _ _ _ h.inv]


def rig : l.Rig where
  shape := Quake.rotateShape l h.order
  side := false
  active := t.active
  copies := m
  valid z := by
    let a := t.shape.arr false
    let b := (Quake.rotateShape l h.order).arr false
    obtain ⟨on,off,group⟩ := b.grouped_of t.active (l := a.part t.active true)
      (r := a.part t.active false) rfl (fun _ => (a.mem_part ..).mp)
      (fun _ => (a.mem_part ..).mp)
    refine ⟨group, ?_, h.pos, h.inv⟩
    change b.Blocks t.active m
    intro d
    cases d
    · rw [off]
      have : (a.part t.active false).map b.step = (a.part t.active false).map a.step :=
        List.map_congr_left fun i hi => ite_eq_right (show i ∉ a.part t.active true by
          simp [a.mem_part,(a.mem_part ..).mp hi])
      rw [this]
      exact h.blocks false
    · rw [on]
      have : (a.part t.active true).map b.step =
          ((a.part t.active true).map a.step).map (Step.map l.perm) := by
        rw [List.map_map]
        exact List.map_congr_left fun i hi => ite_eq_left hi
      rw [this]
      exact map_steps (h.blocks true) _ h.inv

abbrev k (t : l.Nest) :=
  Quake.notches ((t.shape.arr false).part t.active true)

include h in
lemma zero : t.D + Tori.disp t.c l.perm (k t) = 0 := by
  rw [h.disp, ← h.blocks.active_sum, Finset.sum_filter, neg_add_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [k, Quake.notches, Arrangement.mem_part]
  split <;> simp

lemma move (z : S.Timbre p) :
    ∃ e : (t.cue z).String false ≃ h.rig.String (turned (k t) z),
       Quake.Spin (((t.shape.arr false).part t.active true).length + 1) e ∧
       Quake.Shuttle (k t) e :=
  Quake.spin_block h.order rfl (fun _ => rfl) rfl

def spinner : t.Spinner where
  ready := h.ready
  rig := h.rig
  k := k t
  n := _
  e z := (h.move z).choose
  spin z := (h.move z).choose_spec.1
  cm z B d := (h.move z).choose_spec.2.carry h.zero.symm h.ready h.rig.fits B d

include h

lemma spun : t.Spun := ⟨h.spinner⟩

lemma shines {z β} (lit : (t.cue z).Lit t.active β) : t.Shines z := by
  refine ⟨h.spinner,β,lit.full,?_,lit.aux⟩
  intro i
  change Tag.F (k t i) ((t.cue z).tag (.inl i)) =
    if t.active i then Tag.residual p _ else β
  rw [lit.leg i]
  simp only [k, Quake.notches, Arrangement.mem_part]
  split
  · exact Tag.F_residual _
  · exact Tag.F_zero _

end TailActive
end Nest

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

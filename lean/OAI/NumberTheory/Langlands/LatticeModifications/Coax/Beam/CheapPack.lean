module
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Brief
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-! # Economical wheels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam

open Touchdown
open Emission Supply PIT
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

section
variable {I : Type} {M : Machine I}
open Forge

-- Strengthening Factory.same, copied with changes from XPWax.
lemma same {σ D D' ι ι' : Type} [Finite σ] [AddCommGroup D] [AddCommGroup D']
    {e : Edict M D ι} {e' : Edict M D' ι'}
    {p : σ → Forge M} {θ θ'}
    (a : Factory p e θ)
    (b : ∀ i, (p i).Backs (θ' i) e')
    {P : I → LoomPlan} (plan : LoomPlan.Sound P e.st e.roles)
    (lithe : Touchdown.Lithe e.st.U (fun i => (P i).l))
    (eq : e.toWharf = e'.toWharf) :
    ∃ x : Wheel p, x.Ok e θ ∧ x.Ok e' θ' ∧ Budget e.st.U (fun i => (P i).l) x.atlas.whole := by
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat σ
  have plan' := plan
  rw [eq] at plan'
  have both (i : σ) :
      Slow e.st.U (fun k =>
        (p i).Deploy (θ i) e ((p i).pack P (t i) e.st.F e.guard k) ∧
        (p i).Deploy (θ' i) e' ((p i).pack P (t i) e'.st.F e'.guard k)) := by
    refine (deploy_slow plan (a.stocks i) (a.backs i) (t i)).and ?_
    rw [eq]
    exact deploy_slow plan' (eq ▸ a.stocks i) (b i) _
  choose k _ q using fun i => ((both i).and (Slow.below (grows_max plan (p i)))).exists
  refine ⟨_, ok_make plan ht (fun i => (q i).1.1), ?_, wheel_budget _ (fun i =>
    pack_budget plan lithe (p i) (a.backs i).axis.supports
      (a.backs i).axis.nonneg (q i).2 _ _)⟩
  rw [eq]
  exact ok_make plan' ht (fun i => (q i).1.2)

end

open XP

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}
variable {x : Years K T} {p : ∀ i, Lamp (x i).bench} {F : Face} {a : ℚ} {m : T.Records}
variable {b : x.Buttons} {s : ℕ → ℕ} {t : Torches x p} {d : Deck U}
variable [Serre.Available.{0}]
variable {σ : Type} [Finite σ]

theorem economical [Service] (u : t.Funds U F a m b s d) {f : σ → Fee}
    (v : ∀ i, (f i).Live F a) :
    ∃ z : t.Wheel F m s f, t.Paid U F a f z ∧ Last d z.atlas.whole := by
  have g : t.Backed U F a m b s := ⟨_, u⟩
  have lithe := change_lithe u.age.decks.lane.symm (lithe_card _)
  have A := u.factory g.life.peer v
  obtain ⟨z, h, _, cost⟩ := same A A.backs u.age.plan_sound lithe rfl
  exact ⟨z, h, change_budget u.age.decks.lane cost⟩

theorem economical_fuse [Service] (u : t.Funds U F a m b s d)
    {L : Daylot σ} (v : L.Ok F s) :
    ∃ z : x.Floatwheel b m L, z.Ready U F ∧ t.Paid U F a (colorless ∘ L.ray) z ∧
      Last d z.atlas.whole := by
  have g : t.Backed U F a m b s := ⟨_, u⟩
  have lithe := change_lithe u.age.decks.lane.symm (lithe_card _)
  obtain ⟨z, h, k, cost⟩ := same (u.age.works v) (u.backs_spokes g.life.peer v)
    u.age.plan_sound lithe rfl
  exact ⟨z, h, k, change_budget u.age.decks.lane cost⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Coax.Beam

module

public import OAI.NumberTheory.Langlands.AxisChart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pigment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Plain
public import OAI.NumberTheory.Langlands.EN.Patchbay.Writes

/-!
# A horizontal page and its binder

Taking a volume (energy unit) gives a tank. Taking markers gives
columns in the path category. Here we

* identify scalar columns on both sides (`trade`), hence act on the
  whole dual page by a matrix (`act`);
* assemble the `Binder` intensional syntax as actual scalar
  endomorphisms, from the horizontal pigment laws;
* check actions at plain inputs are constant;
* realize manuscript calibration matrices on pages: in particular,
  square letters act by actual horizontal delivery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.Truth

variable {p : ℕ} [Fact p.Prime]
  {E : Type} [Field E] [NumberField E]
  {G : Type} [Group G] [TopologicalSpace G]
  {d : ℕ} {S : Sheet E G d}
  {R T : Type*} [Ring R] [Ring T]

theorem after {l h v} {F : (ℕ → Paint p S) →+* R} (a : Truth l h v F) (g : R →+* T) :
    Truth l h v (g.comp F) where
  away_zero z x y := by rw [RingHom.comp_apply, a.away_zero z x y, map_zero]
  adic_zero z x y := by rw [RingHom.comp_apply, a.adic_zero z x y, map_zero]
  height z := by rw [RingHom.comp_apply, a.height z, map_zero]
  deep z x y := by rw [RingHom.comp_apply, a.deep z x y, map_zero]
  shallow z x y := (a.shallow z x y).map g

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.Truth

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

open EN Period
open scoped Ac

variable [Env] [SortTheorem] [UltraResults] {r : Run} {W u : ℕ → PosReal}
  {w : r.Spring W} (t : w.Tank u) (M : ℕ → Type)

abbrev Y := t.patchbay.pageCable

def trade : t.patchbay.Trade M := fun b =>
  { hom := t.exchange M false b
    inv := t.exchange M b false
    hom_inv := by rw [seq_exchange, exchange_self]; rfl
    inv_hom := by rw [seq_exchange, exchange_self]; rfl }

theorem price {b c} (f : Mor (t.port M b) (t.port M c)) :
    t.patchbay.price (t.trade M) f = t.value M b c f :=
  (t.value_apply M b c f).symm

variable (p : ∀ i, M i)

theorem plain_exchange_path (q) (b c) :
    (t.patchbay.path M q).map (t.exchange M b c) =
      (t.patchbay.path M p).map (t.exchange M b c) := by
  conv_lhs => rw [← t.plain_exchange M p b c]
  rw [Patchbay.path_map_const]

variable [PatchTheorem]

abbrev Tile := Matrix r.C.I r.C.I (t.R M)

def act : t.Tile M →+* Mor (t.patchbay.port M t.Y) (t.patchbay.port M t.Y) :=
  (t.patchbay.actor (t.trade M)).toRingHom

theorem act_square (f : r.kit.Square r.C.side M) :
    t.act M ((t.postal M p).square r.C.side f) = t.patchbay.deliver M t.Y t.Y f :=
  t.patchbay.actor_square (t.trade M) (t.postal M p)
    (fun f => by rw [price, postal_ev]; rfl) f

abbrev watch : (t.Tile M) →+* Mor (t.patchbay.tgt t.Y) (t.patchbay.tgt t.Y) :=
  ((t.patchbay.path M p).endHom _).comp (t.act M)

theorem watch_plain (A : t.Tile M) (h : Plain (t.postal M p).proj A) (q) :
    t.watch M q A = t.watch M p A := by
  apply t.patchbay.actor_plain (t.trade M)
  · exact fun b => t.plain_exchange_path M p q false b
  · exact fun b => t.plain_exchange_path M p q b false
  · intro k j
    conv_lhs => rw [← h.entry k j, t.postal_proj, proj_apply]
    rw [Patchbay.path_map_const]

/-- Every path sees the dual of the correct letter approximation. -/
theorem writes_square (q : ∀ i, M i) (f : r.kit.Square r.C.side M) :
    t.patchbay.Writes t.Y t.Y (fun i => f i (q i))
      (t.watch M q ((t.postal M p).square r.C.side f)) := by
  change t.patchbay.Writes _ _ _ ((t.patchbay.path M q).map (t.act M _))
  rw [act_square, Patchbay.path_deliver]
  exact ⟨_, t.patchbay.dial_reps M t.Y t.Y q f, rfl⟩

abbrev scalarPath : t.R M →+* Mor (t.axis false) (t.axis false) :=
  (t.patchbay.path M p).endHom _

def rails : BiproData.On (fun _ : r.C.I => t.axis false) (t.patchbay.tgt t.Y) :=
  (t.patchbay.monoAxes (t.trade M)).conduct (t.patchbay.path M p)

theorem watch_eq (A : t.Tile M) :
    t.watch M p A = (t.rails M p).actor (A.map (t.scalarPath M p)) :=
  ((t.patchbay.monoAxes (t.trade M)).conduct_actor (t.patchbay.path M p) A).symm

theorem cost_one (j) :
    t.patchbay.cost p (t.act M (Matrix.single j j 1)) = 1 :=
  (t.patchbay.cost_actor_single (t.trade M) p j 1).trans (t.patchbay.cost_one p t.rates)

theorem cost_hi (j) :
    t.patchbay.cost p (t.act M (Matrix.single j j ((t.postal M p).hi false r.b))) =
      1 - r.c.ε :=
  (t.patchbay.cost_actor_single (t.trade M) p j _).trans
    (t.patchbay.cost_tail p t.rates (t.enter_leave M) _ (t.leave_enter M p).symm)

/-- Scalar page laws. The postal projection uses marker path p. -/
def ink : Ink r M (t.R M) where
  post := t.postal M p
  wash := t.swash M
  ofO b x := t.swash_ofO M p b x
  plain b x := by
    rw [t.postal_proj]
    exact t.proj_swash M p b x
  prefix_first x := t.swash_head M p x

def base (b) : Mor (t.axis b) (t.axis b) →+* t.R M :=
  (t.valueEnd M b).comp ((t.patchbay.const M).endHom _)

theorem dye_eq (b) :
    (t.ink M p).dye b = (t.base M b).comp (t.shade b) := by
  exact RingHom.ext fun x => t.swash_plain M b x

variable [PigmentTheorem]

def binder : Binder r M (r.fuel W u) (t.R M) where
  ink := t.ink M p
  truth b := by
    rw [dye_eq]
    exact (t.pigment.truth b).after _
  stripe := t.ribbon M
  proj_stripe z := by
    change (t.postal M p).proj _ = _
    rw [postal_proj, proj_apply, ribbon_apply, Patchbay.path_map_const]
  stripe_num z := t.ribbon_num M z
  soft {z} h := (t.pigment.soft h).map ((t.patchbay.const M).endHom _)

theorem scalarPath_stripe (z) :
    t.scalarPath M p ((t.binder M p).stripe z) = t.hue z := by
  change (t.patchbay.path M p).map (t.ribbon M z) = _
  rw [ribbon_apply, Patchbay.path_map_const]

end OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

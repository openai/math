module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Winnings
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-!
# Use an available crown to win
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter Program Wall
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} [U.CI]
  {f : Fleet R p} {r : Station I l y} {v : Viewport U}
  {a : Badges}
  {ok : l.Quake → Prop}
  {b : Bank}

public lemma Beat.shelf
    {R₀ : Roster} {Q : Shape R₀} {O : Layer Q} {M : Farm O}
    {w : Ward M (U.Sky (r.poses a))}
    (hit : Beat (b.program r a U f v) w)
    (law : f.ShelfLaw l ok) (hv : r.Valid U a)
    (ho : ∀ z ∈ a.slots, ok (r.v0.quake z))
    (width : ∀ i, v.width i = 1) (e) :
    (sheet hit.valid e).surface.Shelf
      (b.program r a U f v).home (r.s0.wage r.x ⊤ a) := by
  have base : (sheet hit.valid e).surface.Shelf
      (r.Home U a) (r.s0.wage r.x ⊤ a) :=
    law r (fun i => (e i).D) (fun i => (e i).has)
      hv ho (r.live_top U a) width (hit.valid e)

  have rich := (hit.gavel.upper e).rich
  refine ⟨rich, b.isOpen .., fun {c} hc => ?_⟩
  have atHome := ((base.forms c).congr fun x hx =>
    (hit.gavel.ready.fee_const c x (b.home _ _ _ hx)).symm).env
  rw [← hit.gavel.ready.tab_const rich c, hit.collapse]
  rw [Ward.tab, atHome, base.height hc]

@[expose] public def Files (l : S.Scope p) (ok : l.Quake → Prop) (c : Census) :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] (g : Rise l B) (z : g.Tags),
    (∀ i, (g.quake z i).Legal) → (∀ i, (g.quake z i).Standard) →
    (∀ i, ok (g.quake z i)) →
    ∃ D : Diadem g, ∃ k : Crown D, c.accept k ∧ D.Fits z

variable {c : Census}

public lemma growth [Nonempty f.Single]
    (law : f.ShelfLaw l ok) (files : Files l ok c) (drum : Drum b f l c)
    (hv : r.Valid U a)
    (ho : ∀ z ∈ a.slots, ok (r.v0.quake z))
    (width : ∀ i, v.width i = 1) :
    (b.program r a U f v).Grows (r.s0.wage r.x ⊤ a) := by
  let g : Rise l a.slots :=
    ⟨fun i => y i, fun i => (hv.legal i i.prop).neutral⟩
  let G : g.Guard y a.slots := ⟨.refl _, fun _ => rfl⟩
  obtain ⟨_,k,hk,fit⟩ := files g (G.tags r.v0)
    (fun i => hv.legal i i.prop) (fun i => hv.standard i i.prop) (fun i => ho i i.prop)
  obtain ⟨X,hx⟩ := k.nonempty
  have hit := drum r hv width G hk fit X hx (G.views_iff.mpr rfl)
  exact (hit.gavel.saturation (hit.shelf law hv ho width)).2

omit [GenericKit] [Serre.Available] in
public lemma viewport (U : UFrame I) [h : U.CI] :
    ∃ v : Viewport U, ∀ i, v.width i = 1 := by
  obtain ⟨m,hm⟩ := h.exists_tendsto
  refine ⟨⟨fun _ => 1, fun _ => one_pos, fun i => (m i : ℝ) + 1, fun _ => by positivity,
    fun H => ?_⟩, fun _ => rfl⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop H)]
    with i (hi : H ≤ m i)
  exact (one_mul H).le.trans (hi.trans (le_add_of_nonneg_right zero_le_one))

public theorem winnings
    (law : f.ShelfLaw l ok) (files : Files l ok c) (drum : Drum .double f l c) :
    f.Winnings l ok := by
  intro y I U _ r a hv ho t ht ε hε
  by_cases have_eval : Nonempty f.Single
  · obtain ⟨v,width⟩ := viewport U
    obtain ⟨arr,ar,good⟩ := growth law files drum hv ho width t ht ε hε
    refine ⟨arr,?_,good.mono fun i hi d hd e => ?_⟩
    · unfold arrays mass unit at ar
      simp only [Bank.program, Reserve.top_mass, Reserve.top_unit] at ar
      exact ar
    have hd₀ : v.width i * t ≤ d := by rwa [width,one_mul]
    exact (hi d hd₀).2 (.pin e)
  · exact ⟨_,rolls.empty,.of_forall fun _ _ _ e => (have_eval ⟨e⟩).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fractions
public import OAI.NumberTheory.Langlands.LatticeModifications.Safe
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour.Kick

/-!
# Stable printing from pointwise stub supply
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour

open scoped Ac
open Supply PIT Emission Filter

open Dust

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) (U : UFrame I)
variable [Serre.Available.{0}]
variable {g U}
  {a a' : S.Record} {b b' : T.Records}
  {F : Foot ((x.year v).rod a) U ((y.years w).rod b)}
  {F' : Foot ((x.year v).rod a') U ((y.years w).rod b')}

private lemma transfer (t : g.Ticket F) {X Y Y' : K} (e : Y = Y')
    {f : x.Msg X Y} {f' : x.Msg X Y'}
    {p : ∀ i, (y i).Msg X X}
    {h : ∀ i, (y i).Msg X Y} {h' : ∀ i, (y i).Msg X Y'}
    (hf : ArrowEq f f') (hh : ∀ᶠ i in U.f, ArrowEq (h i) (h' i))
    (s : g.Follows (x.pair (aid _) f) (fun i => (y i).pair (p i) (h i))) :
    g.Follows (x.pair (aid _) f') (fun i => (y i).pair (p i) (h' i)) := by
  subst Y'
  rw [← hf.eq]
  apply (t.tracks_iff ..).mpr
  apply ((t.tracks_iff ..).mp s).congr
  exact hh.mono fun i hi => by simp only [hi.eq]

variable [ChartKit]

lemma nested (o : g.Open U) (t : g.Ticket F) (t' : g.Ticket F') (ha : a'.Enlarges a)
    (hb : ∀ᶠ i in U.f, (b' i).Enlarges (b i)) :
    Coinage.NestedOn (x := x.year v) (y := y.years w) a.tray.kit.tokens F F' := by
  obtain ⟨_, sx, sy⟩ := o.shine
  have e := sx.toReady.extendsSafe t.admits.sound t'.admits.sound ha
  intro c d f p h f' h' hc hf hh s
  have ht : Housed a.tray.kit.tokens (d.g - c.g) :=
    fun k hk => sub_eq_zero.mpr (hc k hk).symm
  apply (t'.sail_iff ..).mpr
  refine transfer t (by rw [e.collect ht]) (e.lift hf ht) ?_ ((t.sail_iff ..).mp s)
  filter_upwards [hb, t.admits.reaches, t'.admits.reaches, sy, hh]
    with i hi r r' hy hk
  rw [r.2, r'.2]
  exact (hy.toReady.extendsSafe r.1 r'.1 hi).lift hk (by rw [← r.2]; exact ht)

theorem print_of_supply (o : g.Open U)
    (s : ∀ (a b), g.Admits U a b →
      ∃ F : Foot ((x.year v).rod a) U ((y.years w).rod b), g.Stub F) : g.Printed U := by
  choose φ hφ using s
  have tk a b h : g.Ticket (φ a b h) := (hφ a b h).ticket
  obtain ⟨_, sx, sy⟩ := o.shine
  apply printed_of_exists
  refine ⟨⟨g.Admits U, φ⟩, ?_, fun a b h => (tk a b h).replicates, tk⟩
  refine ⟨?_, fun a b h => (tk a b h).issues₂ o.seeds (sy.mono fun _ hi => hi.seeds),
    fun _ _ _ _ h k => nested o (tk _ _ h) (tk _ _ k),
    o.works, fun _ _ h k l => ⟨h, k, l⟩⟩
  refine ⟨.of_forall fun _ => Set.Subset.rfl, .of_forall fun _ => Set.Subset.rfl, ?_⟩
  intro q hq
  have r : E.rank (E.aux q) = q := o.on.aux (by exact_mod_cast hq.le)
  exact ⟨E.aux q, (sx.rank _).trans r, sy.mono fun _ hi => (hi.rank _).trans r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour

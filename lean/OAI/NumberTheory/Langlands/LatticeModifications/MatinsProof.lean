module

public import OAI.NumberTheory.Langlands.LatticeModifications.Siesta.Coal
public import OAI.NumberTheory.Langlands.LatticeModifications.Matins
public import OAI.NumberTheory.Langlands.LatticeModifications.EntrySunrise

/-!
# Morning proof (compare `EntrySunrise` and `PIT.DayCash.Bill`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter Siesta Fire

namespace PIT
open Fire Cube Finset
variable {I D : Type} [AddCommGroup D] {M : Machine I} {E : Battery M}
  {s : Station I} {d : Deck s.U} {n : ℕ} {Y : Fin n → I → Tokens}

private theorem lit_ks [GapKit]
    {p : Lamps M} (lp : ∀ i, (p i).Balanced)
    (valid : d.Valid) (kit : ∀ᶠ i in s.U.f, d.kit i = s.K i)
    {r : I → Vacuum.RateCard}
    {pay : I → Tokens → Badges} {S : I → Vacuum.Shelf}
    (rem : ∀ᶠ i in s.U.f, Remit (d.tray i) s.F (S i) (pay i))
    (pf : d.epoch.Frozen pay)
    (rat : ∀ᶠ i in s.U.f, Rated (d.tray i) s.F (pay i) (s.s i) (r i))
    {b : ∀ i, Book (M.N i) _root_.OAI.NumberTheory.Langlands.LatticeModifications.Badge}
    (wr : ∀ᶠ i in s.U.f, Stamped (d.tray i) (pay i) (b i) (M.R i))
    {δ} (ashes : ∀ᶠ i in s.U.f, Ashes (d.epoch.inn i)
      (S i) δ r (fun i => (p i).cost) b)
    {w : Qty} (ray : s.F.Sunray w) (height : δ * w.lit.card < n)
    {t : ℚ} (pos : 0 < t)
    (setup : Schedule.SetUp s (w.path (D:=D) t) Y E)
    (cs : ∀ᶠ i in s.U.f, Cohort (fun j => Y j i))
    {l : I → ℕ} {f : ∀ j, StepOp (Y j) E}
    (z : ∀ᶠ i in s.U.f, CashWind (M.R i) (p i).cost.rank (l i) _ (Forge.mixer f i))
    (x) :
    OrdKS s x (fun _ => (⊤ : Plate p)) (fun _ => ⊥) f := by
  have plain : ∀ᶠ i in s.U.f, ∀ j, (Y j i).Plain :=
    z.mono fun _ ⟨_,_,g⟩ j => (g j).steps.plain
  intro A m a fits k
  have g := DayCash.bill kit setup plain a fits
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [noon_wind ashes valid rem pf rat wr ray height pos cs g z (half_pos he),z,g]
    with i earn ⟨_,runs,_⟩ g
  have u : 0 < s.unit m i := Scale.unit_pos ..
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg _ u.le)]
  · apply lt_of_le_of_lt _ (half_lt_self he)
    rw [div_le_iff₀ u,gap_cost (lp i) (grade_valid ..) g.sub g.step runs]
    exact earn k
  · rw [(lp i).value]
    exact Length.nonneg ..

end PIT

private lemma wreath_le {N : Ac.{0}} [Tensor N]
    {r : Graded N Grade} {p : ButtonPass r} {n} {A} {v} {E : Tokens}
    (w : r.book.Twisted p n A v) (h : ∀ B x, p B x → B ⊆ E) :
    A ⊆ E := by
  induction w with
  | atom g => exact h _ _ g
  | pair e _ _ l r => rw [← e.eq]; exact Finset.union_subset l r

namespace Emission.Years

variable [GapKit] [BareRunLaw]

private theorem go {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons}
      {δ : ℕ} {d : Deck U} {F : Face} {m : T.Records} {pay r S b}
    (h : x.Matins U p δ d F m pay r S b) : x.ShortDay U p (fun _ => δ) d F m := by
  let lp := h.lamp
  have aboard : Aboard (m.station U F) (x.lamp m) := {
    toAdjusted := Theme.Records.adjusted h.decks
    furnished i := (lp i).toFurnished
    bound := ⟨_,.of_forall fun i => (lp i).unit.le⟩
    positive := h.bright
    full i := (lp i).toFull
  }
  refine ⟨h.toEquipped,h.nonempty,h.decks,h.sound,h.bright,?_⟩
  intro w E ray one k t pos q slice
  obtain ⟨Y,radii,setup,runs⟩ := slice
  obtain ⟨f,u,_,v⟩ := runs (fun _ => ())
  have z : ∀ᶠ i in U.f,
      CashWind ((x.machine m).R i) (x i).bench.rank (count (k i) t)
        (fun j => Y j i) (Forge.mixer f i) := by
    filter_upwards [v,h.heated] with i g y
    obtain ⟨_,mix,mul⟩ := g
    refine ⟨_,mix,fun j => ButtonPass.wreath_cash (mul j)
      (u:=mesh (k i) • w) ?_⟩
    rintro B b ⟨chip,_,allowed⟩
    exact ⟨chip.steps rfl,y B chip.legal (chip.steps rfl) b allowed,chip.width⟩
  have cs : ∀ᶠ i in U.f, Cohort (fun j => Y j i) := by
    filter_upwards [v,one] with i g o
    obtain ⟨_,_,mul⟩ := g
    obtain ⟨l,hl⟩ := o
    exact ⟨l, fun j a ta => hl a (wreath_le (mul j) (fun _ _ g => g.1.inside) ta)⟩
  have ks := lit_ks (s := m.station U F) (d := d) (p := x.lamp m) lp h.decks.valid h.decks.kit.symm h.remit h.frozen h.rated h.stamped
    h.ashes ray (by simp [axis,Qty.height,Nat.mul_comm]) pos setup cs z
  refine ⟨Y,radii,setup.usage.toAllowed,
    ⟨setup.usage.spare.roleSpare,setup.usage.regular⟩,
    fun j => Op.ofStep (f j),?_,BareRunLaw.pay (v:=x.viewer m) aboard lp setup ?_ ks⟩
  · filter_upwards [u] with _ e _ _ g
    obtain ⟨_,a⟩ := e _ _ g
    exact ⟨_,a _ rfl⟩
  · exact fun j => z.mono (fun _ ⟨_,_,s⟩ => (s j).steps.plain)

end Emission.Years

theorem matinsLaw [GapKit] [BareRunLaw] : MatinsLaw := ⟨Emission.Years.go⟩

end OAI.NumberTheory.Langlands.LatticeModifications

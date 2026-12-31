module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Calculus of specialization and of stepped cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror
open scoped Ac
open Filter Topology

namespace Dye

variable {N C : Ac} [Tensor N] [Abel C] [Measured C]
variable {N' C' : Ac} [Tensor N'] [Abel C'] [Measured C']
variable {G : Palet N C} {L : Shop G} {H : Palet N' C'} (d : Dye L H)

variable {X Y : N} {a a' : G.Cut X} {b : G.Cut Y}

theorem mono (ha : L.sal a) (ha' : L.sal a') (h : a ≤ a') : d.sp a ≤ d.sp a' := by
  have t : G.Leads a (aid X) a' := by simpa only [Palet.Leads, G.map_aid]
  simpa only [d.f.map_aid, Palet.Leads, H.map_aid] using d.leads ha ha' t

@[simp]
theorem top : d.sp (⊤ : G.Cut X) = ⊤ := by
  refine H.size_eq le_top ((div_left_inj' H.pos.ne').mp ?_)
  rw [d.size (L.top _), G.size_top, H.size_top, d.rank,
    mul_div_cancel_left₀ _ H.pos.ne', mul_div_cancel_left₀ _ G.pos.ne']

@[simp]
theorem bot : d.sp (⊥ : G.Cut X) = ⊥ := by
  refine (H.size_eq bot_le ((div_left_inj' H.pos.ne').mp ?_)).symm
  rw [d.size (L.bot _), G.size_bot, H.size_bot, zero_div, zero_div]

theorem moves {g : Mor X Y} (ha : L.sal a) (hb : L.sal b)
    (h : G.Moves a g b) : H.Moves (d.sp a) (d.f.map g) (d.sp b) := by
  have hi := d.f.map_isIso h.iso
  refine ⟨hi, H.size_eq (d.leads ha hb h.leads) ((div_left_inj' H.pos.ne').mp ?_)⟩
  rw [H.map_size_iso hi, d.size ha, d.size hb, h.size]

theorem map_iso {g : Mor X Y} (ha : L.sal a) (hg : g.IsIso) :
    H.map (d.f.map g) (d.sp a) = d.sp (G.map g a) :=
  (d.moves ha (L.map g ha) (G.moves_map a hg)).eq

theorem moves_wr (ha : L.sal a) (Y : N) :
    H.Moves (H.wr (d.sp a) (d.f Y)) (d.f.mul ..).hom (d.sp (G.wr a Y)) :=
  ⟨(d.f.mul ..).hom_isIso, (d.wr ha Y).symm⟩

/-- Specialization cannot increase prices. -/
theorem cost (g : Mor X Y) (ha : L.sal a) (hb : L.sal b) :
    H.cost (d.sp a) (d.f.map g) (d.sp b) / H.W ≤ G.cost a g b / G.W := by
  have lo := L.sup (L.map g ha) hb
  unfold Palet.cost
  rw [sub_div, sub_div, d.size hb, ← d.size lo]
  refine sub_le_sub (div_le_div_of_nonneg_right (H.size_mono ?_) H.pos.le) le_rfl
  exact sup_le (d.leads ha lo le_sup_left) (d.mono hb lo le_sup_right)

end Dye

namespace Loom

variable {I : Type} {U : UFrame I} {A : I → Gear}
variable (L : Loom U A)

abbrev Fam (X : L.P.cat) := ∀ i, (A i).c.Cut (X.val i)

variable (X : L.P.cat)

theorem mono {s t : L.Fam X} (h : ∀ i, s i ≤ t i) :
    L.knit X s ≤ L.knit X t := by
  rw [← sup_eq_right, ← L.sup]
  exact congrArg _ (funext fun i => sup_eq_right.mpr (h i))

@[simp]
theorem top : L.knit X (fun _ => ⊤) = ⊤ := by
  obtain ⟨s, hs⟩ := L.onto X ⊤
  exact top_unique (hs ▸ L.mono X fun _ => le_top)

@[simp]
theorem bot : L.knit X (fun _ => ⊥) = ⊥ := by
  obtain ⟨s, hs⟩ := L.onto X ⊥
  exact bot_unique (hs ▸ L.mono X fun _ => bot_le)

theorem eventually_mono {s t : L.Fam X} (h : ∀ᶠ i in U.f, s i ≤ t i) :
    L.knit X s ≤ L.knit X t := by
  rw [← sup_eq_right, ← L.sup]
  symm
  refine L.H.c.size_eq (L.mono X fun _ => le_sup_right)
    ((div_left_inj' L.H.c.pos.ne').mp ?_)
  refine tendsto_nhds_unique ((L.size ..).congr' ?_) (L.size ..)
  filter_upwards [h] with i hi
  simp only [sup_eq_right.mpr hi]

theorem congr {s t : L.Fam X} (h : ∀ᶠ i in U.f, s i = t i) :
    L.knit X s = L.knit X t :=
  le_antisymm (L.eventually_mono X (h.mono fun _ e => e.le))
    (L.eventually_mono X (h.mono fun _ e => e.ge))

theorem inf (s t : L.Fam X) :
    L.knit X (fun i => s i ⊓ t i) = L.knit X s ⊓ L.knit X t := by
  apply L.H.c.size_eq
  · exact le_inf (L.mono X fun _ => inf_le_left) (L.mono X fun _ => inf_le_right)
  · apply add_left_cancel (a := L.H.c.size (L.knit X s ⊔ L.knit X t))
    rw [L.H.c.modular, ← L.sup]
    apply (div_left_inj' L.H.c.pos.ne').mp
    rw [add_div, add_div]
    refine tendsto_nhds_unique (((L.size ..).add (L.size ..)).congr ?_)
      ((L.size ..).add (L.size ..))
    intro i
    rw [← add_div, ← add_div, (A i).c.modular]

theorem moves_wr (s : L.Fam X) (Y : L.P.cat) :
    L.H.c.Moves (L.H.c.wr (L.knit X s) (L.e Y)) (L.e.mul ..).hom
      (L.knit (X ⊗ₒ Y) (fun i => (A i).c.wr (s i) (Y.val i))) :=
  ⟨(L.e.mul ..).hom_isIso, (L.wr X s Y).symm⟩

variable {X} {Y : L.P.cat}

abbrev co (f : Mor X Y) (i : I) : Mor (X.val i) (Y.val i) :=
  (L.P.incl.map f).coord i

theorem cost (f : Mor X Y) (s : L.Fam X) (t : L.Fam Y) :
    Tendsto (fun i => (A i).c.cost (s i) (L.co f i) (t i) / (A i).c.W) U.f
      (𝓝 (L.H.c.cost (L.knit X s) (L.e.map f) (L.knit Y t) / L.H.c.W)) := by
  simp only [Palet.cost, L.map, ← L.sup, sub_div]
  exact (L.size ..).sub (L.size ..)

theorem leads (f : Mor X Y) (s : L.Fam X) (t : L.Fam Y)
    (h : ∀ᶠ i in U.f, (A i).c.Leads (s i) (L.co f i) (t i)) :
    L.H.c.Leads (L.knit X s) (L.e.map f) (L.knit Y t) := by
  rw [Palet.Leads, L.map]
  exact L.eventually_mono _ h

theorem comap (f : Mor X Y) (t : L.Fam Y) :
    L.knit X (fun i => (A i).c.comap (L.co f i) (t i)) =
      L.H.c.comap (L.e.map f) (L.knit Y t) := by
  apply L.H.c.size_eq
  · rw [← L.H.c.map_le, L.map]
    exact L.mono _ fun i => ((A i).c.map_le _).mpr le_rfl
  · have hc := L.cost f (fun _ => ⊤) t
    simp only [L.top, Palet.cost_comap, top_inf_eq, sub_div] at hc
    have hs := (L.size X (fun _ => ⊤)).sub
      (L.size X (fun i => (A i).c.comap (L.co f i) (t i)))
    rw [L.top] at hs
    exact (div_left_inj' L.H.c.pos.ne').mp (sub_right_injective (tendsto_nhds_unique hs hc))

end Loom
end OAI.NumberTheory.Langlands.LatticeModifications.Mirror

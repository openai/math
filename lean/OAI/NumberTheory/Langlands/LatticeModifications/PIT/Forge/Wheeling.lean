module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Buttonroll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arc
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Segment
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture

/-!
# Rail slices licensed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Forge

open Supply Filter Cube Finset

variable {I D ι : Type} {M : Machine I}
variable {p : Forge M} {s : Station I} {g : Guard M}
variable {i : I} {t : ℚ} {x : p.Box} {b : I → p.Rails → ℕ}
variable (h : p.Loaded s g (x i))
variable (f : Arc.Fits (x i).k t (b i))

namespace Box

abbrev part (x : p.Box) (t : ℚ) (b : I → p.Rails → ℕ) (j : p.Rails) (i : I) : Tokens :=
  (Arc.part (x i).k t (b i) j).biUnion (x i).word

lemma gain (x : p.Box) (t b i v) :
    (x.grid.slice t b i).gain v = deg (fill (x.part t b) v i) := by
  change deg ((sectionAt (x i).k t (b i) v).biUnion (x i).word) = _
  rw [Arc.entire, biUnion_biUnion]
  rfl

end Box

include h
lemma Loaded.rack : (x.grid.rack i).Sound :=
  (x i).panel.sound _ h.disj (fun j d => (h.spark j d).1)

lemma Loaded.guard (c : g.Coherent i) (j w) : g.accepts i ((x.grid.rack i).grab j w) :=
  (x i).panel.accepts_grab _ c h.disj (fun j d => (h.spark j d).2.1) w

lemma Loaded.inside (w) : (x.grid.rack i).bag w ⊆ (x i).foot :=
  biUnion_subset.mpr fun j _ => (h.chip j).inside

lemma Loaded.parts :
    Pairwise fun j k => Disjoint (x.part t b j i) (x.part t b k i) :=
  fun _ _ n => ((x i).panel.join h.disj (Arc.disj _ _ _ n)).disj

lemma Loaded.sound : (x.grid.slice t b i).Sound where
  rank := h.rack.rank
  bot := by
    change deg ((sectionAt (x i).k t (b i) ⊥).biUnion (x i).word) = 0
    rw [Arc.bot, biUnion_empty, deg_empty]
  id j _ := h.rack.id j _
  seq j _ _ _ a d := h.rack.seq j (Arc.mono _ t (b i) a) (Arc.mono _ _ _ d)

include f
lemma Loaded.play (d) :
    ∃ cols, p.Play s x.foot x.k t (x.grid.slice t b i) (fun j => x.part t b j i) d cols := by
  let P := (x i).panel
  let w := Arc.part (x i).k t (b i)
  refine ⟨fun j => P.steer d (w j), ?_, ?_⟩
  · intro v z e
    have grade := P.grade_split h.disj (Arc.mono (x i).k t (b i) e.le)
    rw [Arc.diff _ _ _ e] at grade
    refine ⟨grade,fun j g => ?_⟩
    subst d
    exact P.walk _ h.disj j (Arc.mono _ _ _ e.le) (Arc.diff _ _ _ e)
  · exact P.roll_good h.disj d w (Arc.disj ..) f.card (fun _ => f.count_pos)
      (p.Atom s x.foot x.k i)
      (fun j d => ⟨(h.spark j d).1,h.chip j,(h.spark j d).1,(h.spark j d).2.2⟩)

lemma Loaded.width : (x.grid.slice t b i).HasWidth (t • p.x) := by
  intro v
  change deg (undeg (deg ((sectionAt (x i).k t (b i) v).biUnion (x i).word))) = _ ∧
    (undeg (deg ((sectionAt (x i).k t (b i) v).biUnion (x i).word))).width = _
  rw [undeg_deg]
  exact ⟨rfl,f.width_section h.disj (fun j => (h.chip j).width) _⟩

omit h f
lemma supported (x : p.Box) (i r j w) :
    (M.bench i).s.Supports r ((x.grid.rack i).grab j w).arr :=
  (M.bench i).s.supports_passive r _

variable [AddCommGroup D] {e : Edict M D ι} {θ : ℚ →+ Entry I D}

theorem slice_box {r} (u : Usage e.st.U e.st.K e.st.F r x.foot)
    (axis : p.Axis e.st θ) (ht : 0 < t)
    (load : ∀ᶠ i in e.st.U.f, p.Loaded e.st e.guard (x i))
    (fits : ∀ᶠ i in e.st.U.f, Arc.Fits (x i).k t (b i))
    (q : Motion M (p.n+1)) (hq : ∀ᶠ i in e.st.U.f, q i = x.grid.slice t b i) :
    p.Slice e.st x.foot x.k θ t q := by

  refine slice_of_play (x.part t b) ⟨?_,axis.gridFee t,load.mono fun _ h => h.parts,?_,?_⟩ ?_ ?_ ?_
  · rw [(axis.coordinates t).1]
    exact fun c => mul_nonneg ht.le (axis.nonneg c)
  · intro j
    filter_upwards [load,fits] with i h f
    rw [(axis.coordinates t).2]
    exact f.width h.disj (fun j => (h.chip j).width) j
  · filter_upwards [hq] with i eq
    rw [eq]
    exact x.gain t b i
  · filter_upwards [load,hq] with i h eq
    change (M.bench i).rank (q i).ped = _
    rw [eq]; exact h.rack.rank
  · have res : Reserve e.st x.foot := u.enlarge (.of_forall fun _ => le_rfl) (Subset.refl _)
      (.of_forall fun _ => Set.subset_univ _)
    refine res.mono ?_
    filter_upwards [load] with i h
    exact biUnion_subset.mpr fun j _ => h.inside (Arc.part (x i).k t (b i) j)
  · filter_upwards [load,fits,hq] with i h f eq
    rw [eq]; exact h.play f

theorem Deploy.licit (d : p.Deploy θ e x) (basic : e.Basic) {r : Region M}
    (reg : ∀ᶠ i in e.st.U.f, r i ≤ e.region i) :
    x.grid.Licit e.loom θ r where
  usage := d.usage.mono (d.loaded.mono fun _ h => h.inside univ)
  grows := d.grows
  sound := d.loaded.mono fun _ h => h.rack
  width := d.loaded.mono fun _ h j => by rw [d.axis.year]; exact (h.chip j).width
  support := .of_forall fun _ => supported x _ _
  guard := (d.loaded.and basic.guard).mono fun _ ⟨h,c⟩ => h.guard c.1
  motion t ht b bound q hq := by
    refine d.license t ht q (slice_box d.usage d.axis ht d.loaded ?_ q hq)
    exact ((d.grows.eventually (Aligned.eventually_aligned t)).and bound).mono
      fun _ ⟨a,s⟩ => ⟨ht,a,s⟩
  anchor := d.usage.mono (d.loaded.mono fun _ h => h.anchor)
  disj := d.loaded.mono fun _ h =>
    (disjoint_biUnion_left ..).mpr fun j _ => (h.anchor_disj j).symm
  compensates := d.loaded.mono fun i h => by
    rw [d.axis.year]
    change (x i).anchor.width + p.blueprint.total (x i).k = 0
    rw [h.balance, neg_add_cancel]
  rank := d.loaded.mono fun _ h => h.aux
  region := reg

theorem wheelLaw : WheelLaw where
  spoke basic d := d.licit basic
  licit basic h := {
    origin := Parcel.one
    rank := rank_unit _ _
    fee := fun a => (h.deploy a).axis.gridFee
    axis := fun a => (h.deploy a).licit basic (.of_forall fun _ => bot_le)
    fresh := fun _ => .of_forall fun i => by
      change Disjoint ((Batch.unit _).use i) _
      rw [Batch.use_unit]
      exact disjoint_empty_left _
    disj := fun {a b} ne =>
      (((h.disj ne).and (h.deploy a).whole).and (h.deploy b).whole).mono
        fun _ ⟨⟨d,s⟩,t⟩ => d.mono s t
    regions := fun _ _ _ => .of_forall fun _ => disjoint_bot_left
  }

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

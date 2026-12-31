module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Tell
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Job
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plotter

/-!
Roles and regions for Era T1.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
open Supply PIT Emission Mandate Filter

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
    {U : UFrame I} {F G : Face} {m : S.Records}
    (h : Perch x U F G m)


abbrev jobX : Job (x.machine m) := Job.year h.ex m
abbrev jobY : Job (x.machine m) := Job.year h.ey m

/-- Union region at the peak, with roles covering the tester roles,
avoiding both sets of seed roles, and including some role outside
the X tester even if the tester roles were identical. -/
abbrev jobP : Job (x.machine m) :=
  { roles := fun i => ((h.A i).rolesSeed ∪ (h.B i).rolesSeed)ᶜ
    region := fun i => h.jobX.region i ⊔ h.jobY.region i }

variable [Serre.Available.{0}]

structure Staff : Prop where
  x : h.jobX.Valid U
  y : h.jobY.Valid U
  peak : h.jobP.Valid U
  x_inside : h.jobX.Inside U h.jobP
  y_inside : h.jobY.Inside U h.jobP
  regions : ∀ᶠ i in U.f, Disjoint (h.jobX.region i) (h.jobY.region i)
  extra : ManyRoles U fun i => h.jobP.roles i \ h.jobX.roles i
  p_x : ∀ᶠ i in U.f, Disjoint (h.hedgeX.region i) (h.jobP.region i)
  p_role : ∀ᶠ i in U.f, Disjoint (h.hedgeX.roles i) (h.jobP.roles i)
  p_rear : ∀ᶠ i in U.f, Disjoint (h.hedgeY.roles i) (h.jobP.roles i)

theorem staff (v : h.Valid U) (ap : h.toConfig.Apart U) : h.Staff := by
  have vx : h.jobX.Valid U :=
    ⟨v.xok.mono (fun i ok => ok.regionTest),
      ⟨8,v.xok.mono (fun i ok => ok.rolesTest)⟩,
      v.xok.mono fun i ok => ok.regionSeed.mono
        (le_compl_iff_disjoint_right.mpr ok.region_disjoint),
      ⟨8,v.xok.mono fun i ok => ok.rolesSeed.mono
        (le_compl_iff_disjoint_right.mpr ok.roles_disjoint)⟩⟩
  have vy : h.jobY.Valid U :=
    ⟨v.yok.mono (fun i ok => ok.regionTest),
      ⟨8,v.yok.mono (fun i ok => ok.rolesTest)⟩,
      v.yok.mono fun i ok => ok.regionSeed.mono
        (le_compl_iff_disjoint_right.mpr ok.region_disjoint),
      ⟨8,v.yok.mono fun i ok => ok.rolesSeed.mono
        (le_compl_iff_disjoint_right.mpr ok.roles_disjoint)⟩⟩
  have reg : ∀ᶠ i in U.f, Disjoint (h.hedgeX.region i) (h.jobP.region i) :=
    v.mono fun i ok => ok.x.region_disjoint.sup_right
      (ok.y.region_disjoint.mono_left ok.seed_le)
  have extra : ManyRoles U fun i => h.jobP.roles i \ h.jobX.roles i := by
    refine ⟨8, ap.mono fun i ok => ok.room.mono fun j hj => ?_⟩
    exact ⟨fun s => hj (.inl s), fun t => hj (.inr (.inl t))⟩
  have peak : h.jobP.Valid U :=
    ⟨vx.bank.mono (fun _ bk => bk.mono le_sup_left),
      extra.enlarge (Eventually.of_forall fun _ => Set.sdiff_subset),
      (v.and reg).mono fun i e => e.1.x.regionSeed.mono
        (le_compl_iff_disjoint_right.mpr e.2),
      ⟨8, v.mono fun i ok => ok.x.rolesSeed.mono
        (fun _ hj hk => hk (.inl hj))⟩⟩
  exact
    { x := vx
      y := vy
      peak := peak
      x_inside :=
        ⟨ap.mono (fun _ ok _ t s => Set.disjoint_left.mp ok.disjoint s (.inl t)),
          Eventually.of_forall fun _ => le_sup_left⟩
      y_inside :=
        ⟨ap.mono (fun _ ok _ t s => Set.disjoint_left.mp ok.disjoint s (.inr t)),
          Eventually.of_forall fun _ => le_sup_right⟩
      regions := v.mono fun i ok => ok.y.region_disjoint.mono_left ok.test_le
      extra := extra
      p_x := reg
      p_role := Eventually.of_forall fun i => Set.disjoint_left.mpr
        (fun _ hj hk => hk (.inl hj))
      p_rear := Eventually.of_forall fun i => Set.disjoint_left.mpr
        (fun _ hj hk => hk (.inr hj)) }

theorem satellite {h : Perch x U F G m} (st : h.Staff)
    {l : Aglet I} (hl : h.Moon l) {D : Type} (d : D) :
    Parcel (x.machine m) h.hedgeY.st (fun i => (h.jobP.roles i)ᶜ)
      ((h.kiosk l).satellite.sheet d) := by
  have y := (Hedge.Ready.root hl).parcel d
  refine { y with usage := { y.usage with roles := ?_ } }
  filter_upwards [y.usage.roles, st.p_rear] with i ry dis
  exact fun k hk => (le_compl_iff_disjoint_right.mpr dis) (ry k hk)

theorem satellite_rank (l : Aglet I) :
    PIT.rank (x.machine m) U (h.kiosk l).satellite.box = 1 := by
  have k : weight (x.machine m) (h.kiosk l).satellite.box = fun _ => 1 := by
    funext i
    rw [Grain.weight_box]
    exact ((x.machine m).bench i).rank_unit
  rw [PIT.rank, k]
  exact tendsto_const_nhds.limUnder_eq

variable {r : Wall.Roster} {t : Wall.Shape r}
open Peak Rees

structure Spot (a b : Pod t (x.machine m)) (v : Arena t (x.machine m)) : Prop where
  left : a.wharf = h.jobX.wharf (m.station U F)
  right : b.wharf = h.jobY.wharf (m.station U G)
  peak : v.wharf = h.jobP.wharf
    { m.station U (F ∪ G) with pad := 2, starts := fun _ => Tokens.Steps }
  mask : v.mask = (x.viewer m).mask

section
omit [Serre.Available]

private theorem slots_union (F G : Face) : (F ∪ G).slots = F.slots ∪ G.slots :=
  Finset.image_union ..

private theorem name_union (d : Disjoint F.slots G.slots) (n : ℕ) (hn : n ∈ F.slots) :
    F.name n = (F ∪ G).name n := by
  obtain ⟨⟨n,k⟩,hk,rfl⟩ := Finset.mem_image.mp hn
  have eq (j) : (n,j) ∈ F ↔ (n,j) ∈ F ∪ G := by
    have : (n,j) ∉ G := fun hj => Finset.disjoint_left.mp d hn (Face.slot_mem (c := (n,j)) hj)
    simp [this]
  unfold Face.name
  rw [dite_eq_left ⟨k,hk⟩, dite_eq_left ⟨k,(eq k).mp hk⟩]
  apply Nat.find_congr hk
  exact fun j _ => eq j

lemma lane_word_union (d : Disjoint F.slots G.slots) (l : Lane) :
    (l.last F).word = ((l.last (F ∪ G)).onSlots F.slots).word := by
  unfold Marker.word
  change F.slots.image _ = ((F ∪ G).slots ∩ F.slots).image _
  rw [slots_union, show (F.slots ∪ G.slots) ∩ F.slots = F.slots by
    exact Finset.inter_eq_right.mpr Finset.subset_union_left]
  apply Finset.image_congr
  intro n hn
  simp [Marker.token, Marker.onSlots, Lane.last, Lane.marker, name_union d n hn]


end

variable {h} {a b : Pod t (x.machine m)} {v : Arena t (x.machine m)}
variable {l : Aglet I} {p : x.Buttons} {s : ℕ → ℕ}

theorem Spot.marks (sp : h.Spot a b v) (dj : Disjoint F.slots G.slots)
    (g : x.Grown U p s (F ∪ G) m) :
    (h.kiosk l).BothMarks a b v (m.mark (F ∪ G)) where
  left i := by rw [Pod.F, sp.left]; exact lane_word_union dj _
  right i := by rw [Pod.F, sp.right, Finset.union_comm]; exact lane_word_union dj.symm _
  covers i := by
    rw [Pod.F, Pod.F, sp.left, sp.right]
    exact (slots_union F G).subset
  final := by
    rw [sp.peak]
    obtain ⟨_, age⟩ := g
    exact age.decks.finalMarker
  gate := by
    rw [sp.peak]
    obtain ⟨_, age⟩ := g
    exact (age.decks.growing.eventually (eventually_ge_atTop 5)).mono fun _ ge _ => ge

theorem Spot.ready {d : Duo a b v}
    (sp : h.Spot a b v) (dj : Disjoint F.slots G.slots)
    (st : h.Staff) (va : h.ValidAt p s) (mo : h.Moon l) (fits : d.Fits) :
    (h.kiosk l).Ready d := by
  obtain ⟨_, gx⟩ := va.gx
  obtain ⟨_, gy⟩ := va.gy
  exact
    { fits
      slots := by rw [Pod.F, Pod.F, sp.left, sp.right]; exact dj
      nonempty_left := by rw [Pod.F, sp.left]; exact gx.nonempty
      nonempty_right := by rw [Pod.F, sp.right]; exact gy.nonempty
      regions := by rw [sp.left, sp.right, sp.peak]; exact st.regions
      pad := by rw [sp.peak]; exact by change (0:ℚ) ≤ 2; decide
      mask := sp.mask.symm
      yard := by rw [sp.left]; rfl
      seed_role := by rw [sp.peak]; exact st.p_role
      seed_region := by rw [sp.peak]; exact st.p_x
      pred := fun _ => id
      satellite := by
        rw [sp.peak]
        rw (occs := .pos [1]) [sp.right]
        exact satellite st mo _
      left := by rw [sp.left]; exact gx.scenery.final gx.decks
      right := by rw [sp.right]; exact gy.scenery.final gy.decks
      hinge_guard := rfl
      hinge_bank := gx.scenery.regionSeed
      hinge_eye := Eventually.of_forall fun i => (gx.lamp i).rich }

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
import OAI.NumberTheory.Langlands.LatticeModifications.Net

/-!
# Literal registration

Re-register any sight with gauge and marking noise so that its labels
literally match up to an offset. String approximation survives,
hence eventually actual contact through all required depths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type*} {M : Program h K}
  {I : Type*} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

structure Peek {v : Venue l q} {Z} (P Q : v.Pose Z) : Prop where
  offset : Q.offset = P.offset
  pair (z) : ∃ w : l.Window, w.1 = 1 ∧ Q.pair z = (P.pair z).window w

lemma bay_bijective (fit : L.Fit) (a : L.Around d δ r A) :
    Function.Bijective a.bay := by
  refine ⟨fun _ _ e => Patch.slot_injective fit (congrArg Subtype.val e), ?_⟩
  intro z
  rcases Finset.mem_insert.mp (show z.val ∈ L.slots by rw [← a.slots]; exact z.property)
      with e|e
  · exact ⟨false,Subtype.ext e.symm⟩
  · exact ⟨true,Subtype.ext (Finset.mem_singleton.mp e).symm⟩

namespace Program

structure Spot (M : Program h K) (a : L.Around d δ r A) (Ω : Set (Offset S.n F)) (ρ : ℝ)
    {i} (P : r.poses A i) (y : Bool → l.RootDay L.q.shape) : Prop where
  inside : P.Inside r.x (r.micro i) A
  base : P.label (a.bay false) ∈ M.G
  offset : ∃ g ∈ Ω, P.label (a.bay true) = l.geometry.shift (P.label (a.bay false)) g
  contact : (l.dawn _).Contact L.w (M.depth ρ) (y false) (y true)
  anchor (b) : ∃ z ∈ M.Y, Synch (M.γ * ρ) z (y b)
  sync (b) : Synch M.t (a.bayCast b (y b)) ((P.pair (a.bay b)).string false)

private abbrev move {s t : S.QuakeShape} (e : s = t) (x : l.RootDay s) :=
  cast (congrArg l.RootDay e) x

private lemma gauge {s : S.QuakeShape} {u : l.Quake} (e : s = u.shape)
    (x y : l.RootDay s) (z : u.Pair)
    (j : l.J) (v : l.geometry.V) (t)
    (h : Synch t (move e x) (z.string false)) (g : Synch t (l.dayShift j x) y) :
    Synch t (move e y) ((z.window (1,j⁻¹,v)).string false) := by
  subst s
  change Synch t y (u.shift (j⁻¹)⁻¹ (z.string false))
  rw [inv_inv]
  exact g.symm.trans ⟨fun _ => (h.lat _).smul (.refl ..), h.aux⟩

private lemma look (d : AutoSpace S.n F) (j : l.J) (v : l.geometry.V) :
    l.view d (1,j⁻¹,v) = l.geometry.blur (after j d) v := by
  have hsv : l.geometry.shift d 1 = d := by
    change (Offset.adel 1)⁻¹ • d = d
    rw [map_one, inv_one, one_smul]
  change l.geometry.blur (after j (l.geometry.shift d 1)) v = _
  rw [hsv]

private lemma blur_one (d : AutoSpace S.n F) : l.geometry.blur d 1 = d := by
  change (1 : MGL S.n (Adele F))⁻¹ • d = d
  rw [inv_one, one_smul]

variable {i : I} {P : r.poses A i} {y : Bool → l.RootDay L.q.shape}

lemma Sight.spot (s : M.Sight a Ω ρ P y) :
    ∃ Q, Peek P Q ∧ M.Spot a Ω ρ Q y := by
  obtain ⟨inside,j,loc,sync⟩ := s
  obtain ⟨g,gg,v,eq⟩ := loc.blur
  let e := Equiv.ofBijective a.bay (bay_bijective h a)
  let noise (b : Bool) := if b then v else 1
  let w (b : Bool) : l.Window := (1,(j b)⁻¹,noise b)
  let Q : r.poses A i := ⟨fun z => (P.pair z).window (w (e.symm z)),P.offset⟩
  have qb b : Q.pair (a.bay b) = (P.pair (a.bay b)).window (w b) :=
    congrArg (fun m => (P.pair (a.bay b)).window (w m)) (e.symm_apply_apply b)
  have lb b : Q.label (a.bay b) =
      l.geometry.blur (after (j b) (P.label (a.bay b))) (noise b) := by
    rw [Venue.Pose.label, qb]; exact look ..
  have lf := (lb false).trans (blur_one _)
  refine ⟨Q, ⟨rfl,fun z => ⟨w (e.symm z),rfl,rfl⟩⟩, inside, lf.symm ▸ loc.base,
    ⟨g,gg,by rw [lf]; exact (lb true).trans eq⟩, loc.contact, loc.anchor, fun b => ?_⟩
  obtain ⟨x,hx,gx⟩ := sync b
  rw [qb]
  exact gauge (a.shape _ (L.slot_mem b)).symm x _ (P.pair (a.bay b)) _ (noise b) _ hx gx

private lemma link {s : S.QuakeShape} {u v : l.Quake} {w : S.clock.Panel → ℝ}
    {t c g} (e : s = u.shape) (f : s = v.shape) (tag : u.tag = v.tag)
    (x y : l.RootDay s) (b : u.Pair) (d : v.Pair)
    (hx : Synch t (move e x) (b.string false))
    (hy : Synch t (move f y) (d.string false))
    (xy : (l.dawn _).Contact w c x y)
    (lb : d.label = l.geometry.shift b.label g)
    (small : ∀ j, (s.arr false).boxSpeed p w j * c ≤ t) : b.Link d w c g := by
  obtain rfl := Scope.Quake.ext (e.symm.trans f) tag
  subst s
  exact ⟨lb, rfl, ((LinkBox.mono hx.symm small).trans ((Box.link xy).trans
    (LinkBox.mono hy small))).box⟩

def Close (M : Program h K) (ρ) :=
  ∀ j, (L.q.arr false).boxSpeed p L.w j * M.depth ρ ≤ M.t

lemma Spot.linked (s : M.Spot a Ω ρ P y) (c : M.Close ρ) :
    P.Linked L.base L.arm L.w (M.depth ρ) Ω := by
  obtain ⟨g,hg,e⟩ := s.offset
  exact ⟨(a.bay false).property,(a.bay true).property,g,hg,
    link (a.shape _ (L.slot_mem false)).symm (a.shape _ (L.slot_mem true)).symm
      (a.pair i) _ _ (P.pair (a.bay false)) (P.pair (a.bay true))
      (s.sync false) (s.sync true) s.contact e c⟩

open _root_.Topology

lemma Good.close (g : M.Good) : ∀ᶠ ρ in 𝓝 (0 : ℝ), M.Close ρ :=
  eventually_all.mpr fun j =>
    (continuous_const.mul (continuous_const.mul continuous_id')).continuousAt.eventually
      (ge_mem_nhds (by simpa using g.synch))

def hold (M : Program h K) (ρ : ℝ) := min M.t (M.γ * ρ)

def lights (M : Program h K) (V : Set (Offset S.n F)) :=
  M.G ∪ Function.uncurry l.geometry.shift '' (M.G ×ˢ V)

lemma Good.lights (g : M.Good) {V} (hv : IsCompact V) :
    IsCompact (M.lights V) :=
  g.compact.union ((g.compact.prod hv).image
    ((Offset.continuous_adel.comp continuous_snd).inv.smul continuous_fst))

structure Tier (M : Program h K) (ρ : ℝ) (Ω : Set (Offset S.n F)) (n : ℕ) : Prop where
  depth : ((n:ℝ) + 1)⁻¹ ≤ M.hold ρ
  anchor : ∀ z ∈ M.Y, z.Anchored (M.hold ρ) n ∧ z.Bounded n
  label : M.lights Ω ⊆ S.levels n

lemma Good.hold (g : M.Good) (p : 0 < ρ) : 0 < M.hold ρ :=
  lt_min g.synch (mul_pos g.γ p)

lemma Good.tier (g : M.Good) (pos : 0 < ρ) {V} (hv : IsCompact V) :
    ∀ᶠ n in atTop, ∀ Ω ⊆ V, M.Tier ρ Ω n := by
  let := Scope.tilt_separable p
  obtain ⟨m,hm⟩ := S.levels.exists_superset_of_isCompact (g.lights hv)
  have a : ∀ᶠ n in atTop, ∀ z ∈ M.Y, z.Anchored (M.hold ρ) n ∧ z.Bounded n := by
    rw [eventually_all_finite g.finite]
    intro z _
    refine (often_anchor ..).and ?_
    obtain ⟨t,e⟩ := z.exists_bounded
    exact (eventually_ge_atTop t.toNat).mono fun _ h => e.weaken (by omega)
  filter_upwards [a, eventually_ge_atTop m, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (ge_mem_nhds (g.hold pos))] with n an hn hle Ω sub
  refine ⟨by simpa [one_div] using hle, an, Set.Subset.trans ?_ (hm.trans (S.levels.subset hn))⟩
  exact Set.union_subset_union .rfl (Set.image_mono (Set.prod_mono .rfl sub))

private lemma anchored {s : S.QuakeShape} {u : l.Quake} {d : ℝ} {n : ℕ}
    (e : s = u.shape) (ho : s.Ordinary)
    (y z : l.RootDay s) (b : u.Pair)
    (pos : 0 < d)
    (sy : Synch d (move e y) (b.string false)) (sz : Synch d z y)
    (a : z.Anchored d n ∧ z.Bounded n) (c) :
    (b.string c).Anchored d n ∧ (b.string c).Bounded n := by
  subst s
  have anc := (sz.trans sy).anchor_iff.mp a.1
  have bd := ((sz.trans sy).bounded_iff pos).mp a.2
  have eq := Scope.Quake.ordinary_pair ho b c false
  have len := Scope.Quake.word_length_eq u u c false
  refine ⟨⟨fun j => ?_,fun j => ?_⟩, ?_⟩
  · rw [eq.lat j (Fin.cast (congrArg Nat.succ len) j) rfl]
    exact anc.1 _
  · rw [eq.aux]
    exact anc.2 _
  · rw [Bounded, eq.lat _ (Fin.last _) len]
    exact bd

lemma Spot.label (s : M.Spot a Ω ρ P y) (z) : P.label z ∈ M.lights Ω := by
  obtain ⟨_ | _, rfl⟩ := (bay_bijective h a).surjective z
  · exact .inl s.base
  · obtain ⟨g,hg,e⟩ := s.offset
    exact .inr ⟨(_,g), ⟨s.base,hg⟩, e.symm⟩

lemma Spot.quay (s : M.Spot a Ω ρ P y) {n} (t : M.Tier ρ Ω n) : r.Quay A n i P := by
  have bd z c : ((P.pair z).string c).Anchored (M.hold ρ) n ∧ ((P.pair z).string c).Bounded n := by
    obtain ⟨b,rfl⟩ := (bay_bijective h a).surjective z
    obtain ⟨z,hz,sz⟩ := s.anchor b
    exact anchored (a.shape _ (L.slot_mem b)).symm h.ordinary (y b) z (P.pair (a.bay b))
      (lt_of_lt_of_le (by positivity) t.depth) ((s.sync b).mono (min_le_left ..))
      (sz.mono (min_le_right ..)) (t.anchor z hz) _
  exact ⟨⟨fun z => ⟨t.label (s.label _),fun c => (bd z c).2⟩,s.inside⟩,
    fun z c => (bd z c).1.mono t.depth le_rfl⟩

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin

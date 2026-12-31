module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Rereading a point test with changed marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack.Remark

open Filter MGL Tags.String FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {v : I → Venue l y} {j : ℕ}
  (g : l.J)

def frame : l.Window := (1,g⁻¹,1)

def label (d : AutoSpace S.n F) := l.view d (frame g)

def blot (b : Blot S) : Blot S :=
  { b with d := label g b.d }

def move (f : Fleck v j) : Fleck v j :=
  ⟨blot g f.blot, fun i => (f.center i).map (((v i).quake j).shift g)⟩

lemma k_of_k {x : l.RootDay a} {k : l.J} (hk : k ∈ l.dayK (l.dayShift g x)) :
    g⁻¹ * k * g ∈ l.dayK x := by
  obtain ⟨t,ht,h⟩ := l.mem_dayK.mp hk
  have h' := l.synch_dayShift h g⁻¹
  unfold Scope.dayShift at h'
  erw [← l.field.shift_mul, ← l.field.shift_mul, ← l.field.shift_mul,
    inv_mul_cancel, l.field.shift_one] at h'
  exact l.mem_dayK.mpr ⟨t,ht,h'⟩

variable [HaveLocale]

lemma label_inv (d : AutoSpace S.n F) : label g⁻¹ (label g d) = d := by
  let := l.action
  refine (l.geometry_OK.act ..).trans ?_
  rw [show frame g * frame g⁻¹ = 1 by simp [frame]]
  exact l.geometry_OK.view_one d

lemma addr (d : AutoSpace S.n F) (u : Offset S.n F) :
    (Offset.adel u)⁻¹ • label g d = label g ((Offset.adel u)⁻¹ • d) := by
  let := l.action
  have eq (d : AutoSpace S.n F) : label g d = MulOpposite.op g⁻¹ • d := by
    change l.geometry.blur (MulOpposite.op g⁻¹ • l.geometry.shift d 1) 1 = _
    rw [l.geometry_OK.shift_one, l.geometry_OK.blur_one]
  rw [eq, eq]
  exact l.geometry_OK.shift_smul ..

lemma reads {b : Blot S} {x : l.RootDay a} (h : b.Reads x) :
    (blot g b).Reads (l.dayShift g x) := by
  let := l.action
  let F (u : l.Window) := frame g * u * frame g⁻¹
  have maps (u : l.Window) (i : u.2.1 ∈ l.dayK (l.dayShift g x)) :
      (F u).1 = u.1 ∧ (F u).2.1 ∈ l.dayK x := by
    simpa [F, frame] using k_of_k g i
  intro u hu v hv e
  change l.geometry.view (l.geometry.view b.d (frame g)) _ = _ at e
  have m := maps u hu.2.1
  have n := maps v hv.2.1
  have t : F u = F v := by
    refine h ⟨by rw [m.1]; exact hu.1, m.2, trivial⟩
      ⟨by rw [n.1]; exact hv.1, n.2, trivial⟩ ?_
    change l.geometry.view b.d _ = l.geometry.view b.d _
    simp only [F, ← l.geometry_OK.act, e]
    rfl
  exact mul_left_cancel (mul_right_cancel t)

lemma light {f : Fleck v j} {x} (h : f.FirstLight U x) :
    (move g f).FirstLight U (l.dayShift g x) := by
  obtain ⟨m,t,ht,e⟩ := h
  refine ⟨reads g m,t,ht,e.mono ?_⟩
  rintro i ⟨z,hz,q⟩
  exact ⟨_, Option.mem_map_of_mem _ hz, fun k => (q.lat k).smul (.refl ..),q.aux⟩

lemma continuous : Continuous (label g) := by
  let := l.action
  change Continuous ((Function.uncurry l.geometry.view) ∘ (fun x => (id x, frame g)))
  exact l.geometry_OK.continuous.comp (continuous_id.prodMk continuous_const)

/-- Same point test in other markings, year by year.
`u` is the mask-coordinate multiplier translating the two descriptions. -/
structure Splice (w : l.Window) (u : Offset S.n F) (f h : Fleck v j)
    (i : I) : Prop where
  hw : w.1 = 1
  speed : h.blot.w = f.blot.w
  masks (x) : x ∈ f.blot.mask ↔ u*x ∈ h.blot.mask
  addr (x) : h.blot.addr (u*x) = l.view (f.blot.addr x) w
  center : h.center i = (f.center i).map (((v i).quake j).shift w.2.1⁻¹)

lemma remark (f : Fleck v j) (i) : Splice (frame g) 1 f (move g f) i :=
  ⟨rfl,rfl,fun x => by rw [one_mul]; rfl,
    fun x => by rw [one_mul]; exact addr g _ _,
    by simp [move, frame]⟩

variable {w : l.Window} {u : Offset S.n F} {f h : Fleck v j} {i : I}

private lemma window_inv (w : l.Window) (d) :
    l.view (l.view d w) w⁻¹ = d := by
  let := l.action
  exact (l.geometry_OK.move w).left_inv d

omit [HaveLocale] in
private lemma shift_win_inv {q : l.Quake} {s} (w : l.Window) (x : q.String s) :
    q.shift (w⁻¹).2.1⁻¹ (q.shift w.2.1⁻¹ x) = x := by
  rw [← q.shift_mul]
  simp [Scope.Quake.shift_one]

lemma Splice.symm (e : Splice w u f h i) : Splice w⁻¹ u⁻¹ h f i := by
  refine ⟨by simp [e.hw], e.speed.symm, ?_, ?_, ?_⟩
  · intro x
    rw [e.masks, mul_inv_cancel_left]
  · intro x
    obtain ⟨y,rfl⟩ := (Equiv.mulLeft u).surjective x
    change f.blot.addr (u⁻¹*(u*y)) = l.view (h.blot.addr (u*y)) _
    rw [e.addr, window_inv, inv_mul_cancel_left]
  · rw [e.center]
    cases f.center i
    · rfl
    · simp only [Option.map_some,shift_win_inv]

omit [HaveLocale] in
lemma Splice.zone (e : Splice w u f h i) {x t} (hx : x ∈ f.zone i t) :
    x.window w ∈ h.zone i t := by
  obtain ⟨z,hz,q,a,ha,eq⟩ := hx
  refine ⟨((v i).quake j).shift w.2.1⁻¹ z, ?_, ?_,u*a,(e.masks a).mp ha, by rw [e.addr,eq]; rfl⟩
  · rw [e.center]
    exact Option.mem_map_of_mem _ hz
  · rw [e.speed]
    exact ⟨fun k => (q.lat k).smul (.refl ..),q.aux⟩

lemma pair_inv {q : l.Quake} (w : l.Window) (x : q.Pair) :
    (x.window w).window w⁻¹ = x := by
  cases x
  simp only [Scope.Quake.Pair.window, window_inv, shift_win_inv]

lemma pose_inv {o : Venue l y} {Z} (w : l.Window) (x : o.Pose Z) :
    (x.reframe w).reframe w⁻¹ = x := by
  cases x
  simp [Venue.Pose.reframe, pair_inv]

variable {r : Station I l y} {f h : Fleck r.v j}

omit [HaveLocale] in
lemma Splice.spot (e : Splice w u f h i) {A t x} (hx : x ∈ r.spot A f i t) :
    x.reframe w ∈ r.spot A h i t :=
  let ⟨⟨k,hx⟩,b⟩ := hx
  ⟨⟨k,e.zone hx⟩,b⟩

lemma image_spot (e : Splice w u f h i) (A t) :
    (fun x => Venue.Pose.reframe x w) '' r.spot A f i t = r.spot A h i t := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => e.spot hx) ?_
  intro x hx
  exact ⟨_, e.symm.spot hx, by simpa using pose_inv w⁻¹ x⟩

variable {A : Badges}

omit [HaveLocale] in
lemma strict (hr : r.Valid U A) :
    ∀ᶠ i in U.f, (r.s i).Strict p (fun z => (y z).order) A := by
  unfold Schedule.Strict
  rw [eventually_all_finset]
  intro b hb
  obtain ⟨a,c⟩ := hr.strict b hb
  filter_upwards [hr.s.side b hb, (hr.s.color b hb).eventually (a.eventually.and c.eventually)]
    with i eq both
  rw [eq]
  exact both

end OAI.NumberTheory.Langlands.LatticeModifications.Stack.Remark

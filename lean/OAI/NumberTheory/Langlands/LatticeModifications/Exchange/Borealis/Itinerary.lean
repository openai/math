module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Wind

/-!
# Choosing a course
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum Filter Rink WinterClub
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}
variable {H : Face} {wide' : Qty → Prop} {M : Type} [GeneralizedBooleanAlgebra M]
variable (x : Bare e F m c wide) (u : Paid e F m c t a pose) (y : Bare e H m c wide')
variable (d : Deal y.hall x.hall M) (g : Game u.hall y.hall M (Option F))
variable {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
variable (q : Geography W) (area : M → ℝ) (s : ℕ → ℕ)

def pole (F : Face) (v : Qty) (h : ℚ) : F → ℂ :=
  fun i => (Plate.z h - 1) * (v i : ℂ)

theorem pole_in {v : Qty} (pos : ∀ i ∈ F, 0 < v i) {h : ℚ} (hh : 0 < h) :
    pole F v h ∈ x.O.L.tube := by
  intro i
  change 0 < (pole F v h i).im
  simpa [pole] using mul_pos (show 0 < (h : ℝ) by exact_mod_cast hh)
    (show 0 < (v i : ℝ) by exact_mod_cast pos _ i.property)

structure Itinerary where
  watch : Watch x u y d g q area s
  px : Plate (F.light s) 1
  hx : ℚ
  xpos : 0 < hx
  xready : px.Ready hx
  py : Plate (H.light s) 0
  hy : ℚ
  ypos : 0 < hy
  yready : py.Ready hy
  w : Qty
  ws : x.allows w
  uX : Qty
  windyX : Wind F a uX
  v : Qty
  windyY : Wind H a v
  fires : Fires x y d area q.κ (g.m + g.m) w v
  T : ℝ
  nonneg : 0 ≤ T
  bounds (n : ℝ) : 1 ≤ n → ∀ Z, |g.ψ Z| ≤ T / n ^ g.m *
    (y.O.venue.P.price (n • pole H v hy)).mass Z

variable {x u y d g q area s}

theorem Fires.scale {κ : ℝ} {dim : ℕ} {w v : Qty}
    (h : Fires x y d area κ dim w v) {r : ℚ} (hr : 0 < r) :
    Fires x y d area κ dim w (r • v) := by
  intro J _ c hc Ω ε pos
  filter_upwards [h (fun b => c b * r) (fun b => mul_pos (hc b) hr) Ω ε pos] with n hn
  intro j i wj
  exact hn j i fun b => by simpa [← mul_assoc, mul_smul] using wj b

theorem Watch.itinerary [GridAPI] (h : Watch x u y d g q area s) :
    Nonempty (Itinerary x u y d g q area s) := by
  obtain ⟨w,v,ws,white,pos,hv⟩ := h.flames
  obtain ⟨r,hr,windy⟩ := amplify h.left h.aperture white.supports pos
  obtain ⟨uX,hX⟩ := wind h.right h.aperture
  obtain ⟨px,_,_,lift⟩ := Plate.here (F.light s) 1 one_pos
  obtain ⟨b,hx⟩ := lift 1
  obtain ⟨py,hy⟩ := (Plate.here (H.light s)).get
  obtain ⟨T,hT,bounds⟩ := h.sponsor _ (pole_in y windy.strict (Plate.height_pos (H.light s)))
  exact ⟨h, _, _, Plate.height_pos _, hx, _, _, Plate.height_pos _, hy,
    w, ws, uX, hX, _, windy, hv.scale hr, T, hT.le, bounds⟩

namespace Itinerary

variable (k : Itinerary x u y d g q area s)

abbrev J := Party.Box k.py.panel k.py.budget

abbrev rate (j : k.py.Point) := 1 + k.py.grade j

theorem rate_pos (j : k.py.Point) : 0 < k.rate j :=
  add_pos_of_pos_of_nonneg one_pos (k.py.grade_nonneg j)

def last (_ : Itinerary x u y d g q area s) : ℕ := F.light s + 1

def rise (l : ℕ) := ((l : ℚ) + 1) • k.uX

def course : Course W k.J where
  κ := q.κ
  T := k.T
  js := @Finset.univ _ (Fintype.ofFinite _)
  p _ := 1
  v j := q.reach (k.rate (Party.face j) • k.v)
  x0 := q.reach k.w
  last := k.last
  u l := q.reach (k.rise l)
  q l := k.last.choose (l + 1)
  P := q.P
  B := q.B
  R w z := q.η * q.R w z
  G w z := q.η * q.G w z

def collar (_ : Itinerary x u y d g q area s) (η : ℝ) (shift : ℚ) : Collar W where
  R w z := η * q.R w z
  G w z := η * q.G w z
  shift := shift

omit [Serre.Available] [Db.Law] in
private theorem multiplied {W : Type} [TopologicalSpace W] [SMul ℝ W]
    {R G : W → ℝ → ℝ} {κ : ℝ} {d m : ℕ} (h : ExcLead d m κ R G) (η : ℝ) :
    ExcLead d m κ (fun w z => η * R w z) (fun w z => η * G w z) :=
  let ⟨g,c,p,b⟩ := h
  ⟨fun u w z => η * g u w z, continuous_const.mul c,
    fun u hu w z => by rw [mul_left_comm, p u hu, mul_left_comm],
    fun w z => by rw [mul_left_comm, b, mul_left_comm]⟩

theorem valid : k.course.Valid g.m where
  total := k.watch.total
  exc := multiplied k.watch.exc q.η
  kappa := k.watch.kappa
  tax := k.nonneg

theorem exc (η : ℝ) (shift : ℚ) :
    ExcLead (g.m + g.m) g.m k.course.κ (k.collar η shift).R (k.collar η shift).G :=
  multiplied k.watch.exc η

theorem tolerance (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η shift, |η - q.η| ≤ ε → k.course.error (k.collar η shift) ≤ δ := by
  let f (η : ℝ) := k.course.test (fun w => q.η * q.R w 1 - η * q.R w 1)
  have zero : f q.η = 0 := by simp [f, Course.test, Course.block]
  have cont : Continuous f := by
    unfold f Course.test Course.block
    fun_prop
  obtain ⟨ε,pos,h⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := q.η)) δ hδ
  refine ⟨ε/2, by positivity, fun η _ he => ?_⟩
  have h' := h (x := η) (by rw [Real.dist_eq]; exact he.trans_lt (half_lt_self pos))
  rw [zero,Real.dist_eq,sub_zero] at h'
  exact ((le_abs_self _).trans_lt h').le

theorem camp :
    Camp g k.course d (span x q) (span y q) (position x) (ramp x u) area where
  game_good :=
    let ⟨_,h⟩ := k.watch.game
    ⟨_,h.batch⟩
  bare_good :=
    let ⟨_,h⟩ := k.watch.bare
    ⟨_,h.batch⟩
  cover := let ⟨_,h⟩ := k.watch.game; h.right.covers
  whole := k.watch.whole
  mass j i ω := by erw [k.watch.mass, k.watch.reach_add]; rfl
  paid hf j ω := by
    obtain ⟨σ,rfl,rfl⟩ := hf
    erw [k.watch.paid, k.watch.reach_add, σ.width]; rfl
  pull hf j ω := by
    obtain ⟨σ,rfl,rfl⟩ := hf
    exact k.watch.pull j σ ω
  euler := fun hf => k.watch.euler hf
  axis _ := k.watch.center _ _
  step _ := k.watch.fee _ _
  yaw := k.watch.base
  unit := fun j => ⟨@Finset.mem_univ _ (Fintype.ofFinite _) _, rfl⟩

end Itinerary
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

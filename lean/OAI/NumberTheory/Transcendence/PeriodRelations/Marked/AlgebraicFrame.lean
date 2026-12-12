module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GaugeFamilies
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull

/-!
# Frame availability and algebraicity

Consequences of crossing:

* `Soft.eventually_build`: direct sections, after enlargement.
* `ModelQ.frame`: existence after enlargement, any cell.
* `Template.equal_period`: if periods agree at all generic
  points, and generic gauge actions also, then periods agree
  identically after enlargement. In particular transitions
  of dR bases spread.
* Assembly of `Algebraicity`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry CategoryTheory Module Matrix Filter
open Cell Geo Tame ModelQ ConstructibleMaps

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {X : Cell (SchFT A)}
variable {k : Type} [Field k] [CharZero k] {M : ModelQ k} {U : Cell (SchFT M)}
variable {i : ℤ} {n : Type}

/-! ## Availability -/

lemma DFrame.mark [SpreadKit] [QBase (Sp A)] [Fintype n] (d : DFrame X i n) :
    ∃ r : Frame X i n, r.toDFrame = d := by
  obtain ⟨q⟩ := exists_bFrame fun _ x => ⟨d.d (RingHom.id ℂ) x⟩
  exact ⟨⟨q,d⟩,rfl⟩

lemma DChart.build (c : DChart X i) {η : n → c.roof.HN i}
    (h : Build (𝟙 _) η) : Build c.map η :=
  fun s t => ⟨.std _ t,.std _ t,c.computes s _ _,h.frames s _⟩

variable [CrossKit]

lemma Seed.eventually_build [DecidableEq n] [Fintype n] (u : Seed U i n) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x : Fiber U (into e)),
      Build (𝟙 _) (u.restrict x).w := by
  obtain ⟨P,e,h⟩ := u.unit_over
  filter_upwards [eventually_ge_atTop P] with N e' _ x
  intro K _ s t
  refine ⟨.std _ t,.std _ t,DChart.trivialComputes s _ _,?_⟩
  have unit : IsUnit ((u.restrict x).Q (s.comp t)) := by
    rw [Seed.restrict_Q]
    exact h ((s.comp t).comp (into e'))
  obtain ⟨b,eq⟩ := ((u.restrict x).r.unit_cols_iff s (.std _ t) _).mp unit
  exact ⟨b,congrFun eq⟩

lemma Soft.eventually_build (h : Soft U) (i : ℤ) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x : Fiber U (into e)),
      ∃ (m : ℕ) (η : Fin m → x.cell.HN i), Build (𝟙 _) η := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨P,e,h⟩ := ((eventually_ge_atTop M).and (h.eventually_seed i)).exists
  let y := Fiber.std U (into e)
  obtain ⟨m,⟨u⟩⟩ := h e y
  filter_upwards [u.eventually_build,eventually_ge_atTop P] with N g e' _ x
  exact ⟨_,_,g e' (y.lift x _ rfl)⟩

lemma ModelQ.frame (M : ModelQ k) (U : Cell (SchFT M)) (i : ℤ) :
    ∃ (N : ModelQ k) (e : M ≤ N), Markable (Fiber.std U (into e)).cell i := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨P,e,h⟩ := ((eventually_ge_atTop M).and (eventually_resolvable U i)).exists
  let y := Fiber.std U (into e)
  obtain ⟨c,hc⟩ := h e y
  obtain ⟨N,f,g⟩ := ((eventually_ge_atTop P).and (hc.eventually_build i)).exists
  obtain ⟨m,η,h⟩ := g f (.std _ _)
  let x := y.lift (.std U (into (e.trans f))) (into f) rfl
  obtain ⟨r,_⟩ := (Build.dframe ((c.restrict x (.std _ _)).build h)).mark
  exact ⟨N,e.trans f,m,⟨r⟩⟩

/-! ## Equality principle -/

namespace Template
variable [DecidableEq n] [Fintype n] (T T' : Template M n)

omit [CrossKit] in
def sky (R : Run k) (l : Lens) : GL n ℂ :=
  glim l (fun i => T.period (R.visit M i).c)

lemma flight_plain {s : k →+* ℂ} (R : Tune s) :
    T.flight R.plain = (T.sky R.toRun R.lens)⁻¹ * T.period (s.comp M.inc) := by
  have h i : T.response (R.plain.visit M i) = 1 := T.response_plain _
  simp only [flight,h,glim_one,one_mul]
  rfl

lemma flight_gen {s : k →+* ℂ} (L : TuneGen s) :
    T.flight L.tune = (T.sky L.tune.toRun L.lens)⁻¹ * T.period (s.comp M.inc) :=
  T.flight_plain L.tune

lemma crossing_id {s : k →+* ℂ} (L : TuneGen s) (R : Tune s)
    (h : Run.Match L.tune.toRun R.toRun) :
    (T.gsys s M.inc).T (Duo.gauge ⟨L,R,h,RingHom.id _⟩) =
      (T.flight L.tune)⁻¹ * T.flight R := by
  rw [T.crossing]
  rfl

set_option maxHeartbeats 600000 in
lemma equal_period (hp : ∀ s : k →+* ℂ, T.period (s.comp M.inc) = T'.period (s.comp M.inc))
    (s : k →+* ℂ) (hg : (T.gsys s M.inc).T = (T'.gsys s M.inc).T) :
    ∃ (N : ModelQ k) (e : M ≤ N),
      ∀ t : N →+* ℂ, T.period (t.comp (into e)) = T'.period (t.comp (into e)) := by
  let P (_ : k →+* ℂ) (v : Visit M) := T.period v.c = T'.period v.c
  suffices h : ∀ (L : TuneGen s) (R : Tune s), Run.Match L.tune.toRun R.toRun →
      ∀ᶠ i in edge, P (L.t i) (R.visit M i) by
    obtain ⟨N,e,_,_,hh⟩ := TuneGen.compact s P h
    exact ⟨N,e,fun t => hh (.complex t)⟩
  intro L R h
  have eqL : T.sky L.tune.toRun L.lens = T'.sky L.tune.toRun L.lens :=
    glim_congr _ (.of_forall fun i => hp (L.t i))
  have eq := T.crossing_id L R.plain h
  rw [hg, T'.crossing_id L R.plain h, T.flight_gen,T'.flight_gen,T.flight_plain,T'.flight_plain,
      eqL,hp,mul_right_inj,mul_left_inj,_root_.inv_inj] at eq
  let := plain n
  exact ((tracks_glim R.lens _).eq_iff (tracks_glim R.lens _)).mp eq.symm

end Template

/-! ## Transition matrices -/

variable [DecidableEq n] [Fintype n]
local notation "glMap" => GeneralLinearGroup.map

omit [CrossKit] in
lemma ModelQ.eventually_gl (Z : GL n k) :
    ∀ᶠ M : ModelQ k in atTop, ∃ z : GL n M, glMap M.inc z = Z := by
  filter_upwards [eventually_matrix Z.val,eventually_matrix Z⁻¹.val] with M hy hx
  obtain ⟨D,h⟩ := hy
  obtain ⟨D',h'⟩ := hx
  refine ⟨⟨D,D',?_,?_⟩,Units.ext h⟩ <;>
    refine Matrix.map_injective M.injective ?_ <;>
    simp only [Matrix.map_mul,h,h',Units.mul_inv,Units.inv_mul] <;>
    exact (map_one M.inc.mapMatrix).symm

lemma Template.transition (T T' : Template M n) (Z : GL n k)
    (hp : ∀ s : k →+* ℂ,
      T.period (s.comp M.inc) = glMap s Z * T'.period (s.comp M.inc))
    (s : k →+* ℂ) (hg : (T.gsys s M.inc).T = (T'.gsys s M.inc).T) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N,
      ∃ z : GL n N, ∀ t : N →+* ℂ,
        T.period (t.comp (into e)) = glMap t z * T'.period (t.comp (into e)) := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨P,e,w,hw⟩ := ((eventually_ge_atTop M).and (eventually_gl Z)).exists
  let c : MarkChange P n := ⟨fun _ => 1, .const _, w⟩

  have cb t : c.betti t = 1 := map_one _
  let R := T.restrict (into e)
  let R' := (T'.restrict (into e)).mark c
  have ru t : R.period t = T.period (t.comp (into e)) :=
    (T.restricts _).period t
  have rv t : R'.period t = glMap t w * T'.period (t.comp (into e)) := by
    rw [period,cb,inv_one,mul_one,(T'.restricts _).period]
    rfl
  obtain ⟨N,f,h⟩ := R.equal_period R'
    (fun s' => by rw [ru,rv,RingHom.comp_assoc,inc_comp,hp, ← hw]; rfl) s (by
      funext g
      rw [gsys,Groups.RSys.changeFrames_T,cb,one_mul,inv_one,mul_one,
        (T.restricts _).gsys,(T'.restricts _).gsys,inc_comp,hg])
  filter_upwards [eventually_ge_atTop N] with O g _
  refine ⟨glMap (into (f.trans g)) w, fun t => ?_⟩
  have eq := h (t.comp (into g))
  rw [ru,rv] at eq
  exact eq

namespace DFrame
open Template

lemma period_change (r q : DFrame X i n) (b : BFrame X i n)
    {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K} (x : Fiber X t) :
    (cell ⟨b,r⟩ |>.period (s.comp t)).val =
      ((r.d s x).toMatrix (q.d s x)).map s * (cell ⟨b,q⟩ |>.period (s.comp t)).val := by
  let a : Frame X i n := ⟨b,q⟩
  let c : Frame X i n := ⟨b,r⟩
  rw [(Core.frame c).period_cell s x,(Core.frame a).period_cell s x]
  have e := (a.frames s x).period_change (c.frames s x)
  have same : (c.frames s x).b.toMatrix (a.frames s x).b = 1 := Basis.toMatrix_self _
  have h : (1 : Matrix n n ℚ).map (algebraMap ℚ ℂ) = 1 :=
    map_one (algebraMap ℚ ℂ).mapMatrix
  rw [same,h, mul_one] at e
  exact e.symm

lemma eventually_regular (r q : DFrame U i n) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (y : Fiber U (into e)),
      (r.restrict y).Regular (q.restrict y) := by
  obtain ⟨b⟩ := exists_bFrame (U := U) fun _ x => ⟨r.d (RingHom.id ℂ) x⟩
  obtain ⟨s⟩ := M.complex
  let x := Fiber.std U M.inc
  let Z : GL n k := ⟨(r.d s x).toMatrix (q.d s x),
    (q.d s x).toMatrix (r.d s x),
    (Basis.toMatrix_mul_toMatrix ..).trans (Basis.toMatrix_self _),
    (Basis.toMatrix_mul_toMatrix ..).trans (Basis.toMatrix_self _)⟩
  have h := Template.transition (cell ⟨b,r⟩) (cell ⟨b,q⟩) Z (fun u => by
    refine Units.ext ?_
    rw [period_change r q b u x,r.d_congr u s x,q.d_congr u s x]
    rfl) s (by rw [Template.gsys,Template.gsys]; rfl)
  filter_upwards [h] with N g e y
  obtain ⟨z,hz⟩ := g e
  refine ⟨z,?_⟩

  intro K _ u t x' j k
  have eq := congrArg Units.val (hz (u.comp t))
  rw [RingHom.comp_assoc,period_change r q b u (y.comp x'),Units.val_mul] at eq
  have e' := (Units.isUnit _).mul_right_cancel eq
  exact u.injective (congrArg (fun D => D j k) e')

omit [CrossKit] in
lemma Regular.restrict {r q : DFrame X i n} (h : r.Regular q) {u : A →+* B} (x : Fiber X u) :
    (r.restrict x).Regular (q.restrict x) := by
  obtain ⟨Z,h⟩ := h
  exact ⟨glMap u Z, fun s _ y j k => h s (x.comp y) j k⟩

omit [CrossKit] [DecidableEq n] [Fintype n]

lemma ext {r q : DFrame X i n}
    (h : ∀ {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K} (x : Fiber X t),
      r.d s x = q.d s x) : r = q := by
  cases r; cases q
  congr
  funext K _ s t x
  exact h s x

lemma restrict_comp (r : DFrame X i n) {u : A →+* B} {v : B →+* C}
    (x : Fiber X u) (y : Fiber x.cell v) :
    r.restrict (x.comp y) = (r.restrict x).restrict y := by
  apply ext
  intro K _ s t z
  change r.d s ((x.comp y).comp z) = r.d s (x.comp (y.comp z))
  have h : ((x.comp y).comp z).π = (x.comp (y.comp z)).π :=
    (Along.assoc' _ _ _ _ _ _ _ _ _).symm
  have e : (x.comp y).comp z = x.comp (y.comp z) :=
    Fiber.mk.injEq .. |>.mpr ⟨rfl,heq_of_eq h⟩
  exact eq_of_heq (congr_arg_heq (r.d s) e)

lemma restrict_lift (r : DFrame X i n) {u : A →+* B} (x : Fiber X u) {t : A →+* C}
    (y : Fiber X t) (v : B →+* C) (e : v.comp u = t) :
    (r.restrict x).restrict (x.lift y v e) = r.restrict y := by
  subst t
  exact (r.restrict_comp x _).symm.trans
    (eq_of_heq (congr_arg_heq r.restrict (x.comp'_lift y v rfl)))

end DFrame

theorem Algebraicity.of_hypotheses : Algebraicity := by
  intro A _ _ _ ι _ n _ _ X i r q
  refine stratify _ ?_
  intro k _ _ M f
  let x j := Fiber.std (X j) f
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨N,e,h⟩ := ((eventually_ge_atTop M).and (eventually_all.mpr fun j =>
    ((r j).restrict (x j)).eventually_ordinary.and
      (((r j).restrict (x j)).eventually_regular ((q j).restrict (x j))))).exists
  refine ⟨N,e,?_⟩
  intro c g hg j
  let y := Fiber.std (x j).cell (into e)
  have ho := (h j).1 e y
  have hr := (h j).2 e y
  rw [← DFrame.restrict_comp] at ho
  rw [← DFrame.restrict_comp, ← DFrame.restrict_comp] at hr
  dsimp only
  rw [← (r j).restrict_lift ((x j).comp y) _ g hg,
      ← (q j).restrict_lift ((x j).comp y) _ g hg]
  exact ⟨ho.restrict _,hr.restrict _⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked

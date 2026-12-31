module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Lens
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift

/-!
# Sight Jensen experiments

An experiment consists of:
* Trial (motion parameters and analyticity domain, terminal + center
  Galois approximants, Jensen inequality)
* a finite list of markers with sufficient motion budget
* terminal and center window widths `w v`
* a finite list of keys, requests for analytic motion of passive cuts
  (e.g., graphs)
* strength `N`: this controls both the normalized passive temperatures
  and the precision of marker transfer.

Returns: finitely supported weights on terminal samples and a Flow,
conveying passive exactly and markers within relative rank error `10/N`
(on monic markers).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic

variable {p : ℕ} [Fact p.Prime] {d : Drift p} (q : d.Trial)

/-- Keys give cuts in each window for each sample, scaled temperature t
(in width units) and scaled depth s. Key families typically depend on the
passive alphabet and p. -/
structure Bank (X : GradeSys) (Key : Drift p → Type*) where
  cut {d : Drift p} (k : Key d) (x : d.T.X) (w : PosReal) (t s : ℝ) : X.win w

/-- A finite weighted list of terminal samples. -/
structure Samples where
  sample : Shares.{0}
  x (i : sample) : q.U

variable {G : Type}

/-- Sufficient precision for the label field. -/
def Clear (G : Type) : Prop :=
  ∃ n : ℕ, Nat.card G ≤ p ^ n ∧ 100 * (n + 2 : ℝ) ≤ q.contact

def offT : ℝ := q.dt * Real.log p
def offC : ℝ := q.dc * Real.log p

/-- Sufficient movement budget for one marker. -/
structure Mobile (w v N : ℝ) (m : Marker G) : Prop where
  term : 100 * N * w ≤ m.order * Real.exp (m.left - offT q) * q.contact
  center : 100 * N * v ≤ m.order * Real.exp (m.left - offC q) * q.contact

variable {X S : GradeSys} {Key : Drift p → Type*}
variable {H : ℝ} [Mul G]

variable {q} in
/-- A flow conveys specified requests. For a marker, the actual spot at
center lies almost below the flow image of padded marker; for safe markers
the two sides have equal rank so this controls both directed gaps. -/
structure Consigns (L : Lens X S G H) (ρ : Gp p → G) (B : Bank X Key)
    (N : ℝ) (ms : Finset (Marker G)) (keys : Finset (Key d)) {w v : PosReal}
    (s : Samples q) (F : S.Flow w v s.sample) : Prop where
  marker (m) (hm : m ∈ ms) :
    gap (L.spot (m.shift (offC q) (ρ q.gc)) v)
      (F.map (s.sample.vec fun i =>
        (L.pad (m.shift (offT q) (ρ (q.gt (s.x i))))).slot w)) ≤ m.share H * (10 / N)
  key (k) (hk : k ∈ keys) {t : ℝ} (ht : t ∈ Set.Icc 0 N) (a : ℝ) :
    F.map (s.sample.vec fun i => L.plain.copy w (B.cut k (s.x i).val w t a)) =
    L.plain.copy v (B.cut k q.c v t a)

/-- Jensen transfer at this sight. -/
def Lens.Jensen (L : Lens X S G H) (ρ : Gp p → G) (B : Bank X Key) : Prop :=
  ∀ {d : Drift p} (q : d.Trial), Clear q G → ∀ (w v : PosReal), w.val = q.denom * v.val →
  ∀ (N : ℝ), 1 ≤ N →
  ∀ (ms : Finset (Marker G)), (∀ m ∈ ms, Mobile q w v N m) →
  ∀ (keys : Finset (Key d)),
  ∃ (s : Samples q) (F : S.Flow w v s.sample), Consigns L ρ B N ms keys s F

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-!
## Traveling experiments

A convenient sequence-level wrapper of `Lens.Jensen`.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Filter

variable {p : ℕ} [Fact p.Prime] {I : Type*} {U : UFrame I}
  {X S : GradeSeq U} {G : I → Type} [∀ i, Mul (G i)] {H : I → ℝ}
  {Key : I → Drift p → Type*} {B : Batch U}
variable (L : LensSeq X S G H) (M : Route G H B)
  (ρ : ∀ i, Gp p → G i) {d : I → Drift p} (q : ∀ i, (d i).Trial)
  (w v : I → PosReal)

def src (i : I) (x : (q i).U) : Line (G i) (H i) (B.shares i) :=
  (M i).shift (offT (q i)) (ρ i ((q i).gt x))

def tgt : Route G H B :=
  fun i => (M i).shift (offC (q i)) (ρ i (q i).gc)

/-- Conditions on the layouts for traveling. -/
structure Pass : Prop where
  clear : ∀ᶠ i in U.f, Clear (q i) (G i)
  ratio : ∀ᶠ i in U.f, (w i).val = (q i).denom * (v i).val
  mobile : ∃ N : I → ℝ, Tendsto N U.f atTop ∧
    ∀ᶠ i in U.f, ∀ j, Mobile (q i) (w i) (v i) (N i) ((M i).mark j)
  source (x : ∀ i, (q i).U) : L.Full (fun i => src M ρ q i (x i)) w
  target : L.Full (tgt M ρ q) v

variable (A : ∀ i, Bank (X.sys i) (Key i)) (keys : ∀ i, Finset (Key i (d i)))

/-- Returned travel data. -/
structure Travel where
  C : Batch.{0} U
  x (i : I) (s : C.shares i) : (q i).U
  flow : S.Flow w v C
  ferry : L.Ferry flow (fun i s => src M ρ q i (x i s)) (tgt M ρ q)
  key (t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ i in U.f, ∀ h, ∀ k ∈ keys i, ∀ a,
      (flow.atIndex i h).map ((C.shares i).vec fun s =>
        (L.lens i).plain.copy (w i) ((A i).cut k (x i s).val (w i) t a)) =
      (L.lens i).plain.copy (v i) ((A i).cut k (q i).c (v i) t a)

variable {L M ρ q w v}

theorem Pass.travel (h : Pass L M ρ q w v)
    (hJ : ∀ᶠ i in U.f, (L.lens i).Jensen (ρ i) (A i)) :
    Nonempty (Travel L M ρ q w v A keys) := by
  classical
  obtain ⟨N, hN, hm⟩ := h.mobile
  let ms i := Finset.univ.image (M i).mark
  let P (i) (s : Samples (q i)) := ∃ F : (S.sys i).Flow (w i) (v i) s.sample,
    Consigns (L.lens i) (ρ i) (A i) (N i) (ms i) (keys i) (s : Samples (q i)) F
  have hev : ∀ᶠ i in U.f, ∃ s, P i s := by
    filter_upwards [h.clear, h.ratio, hN.eventually (eventually_ge_atTop 1), hm, hJ]
      with i hc hr hn hm' hj
    refine hj (q i) hc (w i) (v i) hr (N i) hn (ms i) ?_ (keys i)
    intro _ hm''
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm''
    exact hm' j
  have hne (i) : Nonempty (Samples (q i)) := by
    obtain ⟨ν, -⟩ := (q i).jensen
    exact ⟨⟨Shares.uniform 1, fun _ => ν.nonempty.some⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : ∀ i, Samples (q i), ∀ᶠ i in U.f, P i (s i) := by
    refine ⟨fun i => if hi : ∃ t, P i t then hi.choose else (hne i).some, ?_⟩
    filter_upwards [hev] with i hi
    rw [dite_eq_left hi]
    exact hi.choose_spec
  let C : Batch U := ⟨fun i => (s i).sample, tendsto_const_nhds.congr' (by
    filter_upwards [hs] with i hi; exact hi.choose.total.symm)⟩
  let F : S.Flow w v C := ⟨fun i => P i (s i), hs, fun _ hi => hi.choose⟩
  refine ⟨C, fun i => (s i).x, F, ?_, ?_⟩
  · refine ⟨fun c => h.source (fun i => (s i).x (c i)), h.target,
      fun i => 10 / N i, hN.const_div_atTop 10, ?_⟩
    exact Eventually.of_forall fun i hi j => by
      rw [← (M i).share j]
      exact hi.choose_spec.marker _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · intro t ht
    filter_upwards [hN.eventually (eventually_ge_atTop t)] with i hit
    exact fun hi k hk => hi.choose_spec.key k hk ⟨ht, hit⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

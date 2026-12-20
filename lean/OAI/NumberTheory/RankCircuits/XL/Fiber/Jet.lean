module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Twine

/-!
# Exact jets

Applying the gluing theorem gives full jet lifting: prescribed elements
of the local rings at points, compatible with some values on the
verticals. Thus all the algebraization hypotheses of Fabric hold.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable [FiberAPI]

lemma Sail.weight (s : Sail q) (d) : weight q s.w d = 1 :=
  weight_one ((axis_param q).one s).le _

namespace Page

local notation "H" => axis q

variable {A : Page q} {f : X} {d : ℕ}

namespace Point
variable (x : A.Point)

open Classical in
/-- Local twisting factor. -/
def twist := stopDelta <| if H ∈ x.R then 1 else H⁻¹

lemma factor : x.twist ∈ x.R ∧ Shine q x.twist ∧
    ∀ w ∈ beams q x.R, ∀ d, weight q w d * w (x.twist ^ d) = 1 := by
  rw [twist,stopDelta_eq]
  split
  next h =>
    exact ⟨x.ring.box.one_mem,Shine.one,fun _ hw _ => by
      rw [weight_one (x.cuts.bound hw h)]; simp⟩
  next h =>
    have k := x.reads.pair.resolve_left h
    refine ⟨k,(inverse_axis q).one,fun _ hw d => ?_⟩
    rw [weight_inv (x.cuts.bound hw k),inv_pow]
    mist only [(axis_param q).ne]

lemma twist_mem : x.twist ∈ A.F := x.le x.factor.1
lemma twist_ne : x.twist ≠ 0 := x.factor.2.1.ne

lemma twist_unit (i : A.Panel) : UnitAt i.W x.twist :=
  i.tick.unit.mpr ⟨x.twist_mem,x.factor.2.1 _⟩

lemma twisted (hf : f ∈ A.L d) : f * x.twist ^ d ∈ x.R := by
  obtain ⟨ff,b⟩ := A.mem_L.mp hf
  exact x.cuts.mem.mpr ⟨by silk [A.safe,x.twist_mem],
    fun w hw => by mist only [b w hw.1,x.factor.2.2 w hw d]⟩

end Point

variable (A)

lemma twisted : f ∈ A.L d ↔ (∀ i : A.Panel, f ∈ i.W) ∧
    ∀ x : A.Point, f * x.twist ^ d ∈ x.R := by
  constructor
  · intro hf
    obtain ⟨ff,b⟩ := A.mem_L.mp hf
    exact ⟨fun i => i.tick.mem.mpr ⟨ff,(b _ i.sail.cut).trans (i.sail.weight d).le⟩,
      fun x => x.twisted hf⟩
  rintro ⟨a,b⟩
  refine A.mem_L.mpr ⟨(A.tick (mast q)).le (a _),?_⟩
  rintro w (⟨r,rfl⟩|⟨s,rfl⟩)
  · have h := ((A.land r).seat_beam (r := r)).mpr rfl
    mist only [(A.land r).cuts.bound h (b _),(A.land r).factor.2.2 _ h d]
  · rw [s.weight]
    exact (A.tick s).val (a _)

lemma clearing (a : ∀ i : A.Panel, f ∈ i.W) :
    ∃ d, ∃ D ∈ A.L d, (∀ i : A.Panel, UnitAt i.W D) ∧ D*f ∈ A.L d := by
  obtain ⟨D,b,u,c⟩ := A.clearB (axis_param q) ((A.tick (mast q)).le (a _))
    (fun s => (A.tick s).val (a _))
  obtain ⟨d,h⟩ := A.section_of_B b
  obtain ⟨e,k⟩ := A.section_of_B c
  exact ⟨_,D,A.mono_L (le_max_left d e) h,
    fun i => i.tick.unit.mpr ⟨A.B_le _ b,u _⟩, A.mono_L (le_max_right d e) k⟩

/-- Arbitrary vertical approximation. -/
lemma matchD {D : X} (df : D ∈ A.F) (nz : D ≠ 0)
    (a : A.Panel → X) (h : ∀ i, a i ∈ A.F) :
    ∃ f ∈ A.F, ∀ s : Sail q, s.w (f - a (A.panel s)) ≤ s.w D := by
  obtain ⟨f,hf,k⟩ := A.approximate a h (fun i => i.sail.w D) (fun i => i.sail.w.pos nz)
  exact ⟨f,hf,fun s => (k s).le.trans
    (((A.same ..).mp (A.panel s).back) df).le⟩

lemma bundle {e k} (high : A.gap ≤ k) {D} (sec : D ∈ A.L e) (nz : D ≠ 0)
    (b : A.Point → X) (bf : ∀ x, b x ∈ A.F)
    (bound : ∀ x, ∀ w ∈ beams q x.R, w (b x) ≤ weight q w (e+k))
    (a : A.Panel → X) (ha : ∀ i, a i ∈ i.W)
    (compat : ∀ (x : A.Point) s, x.On s → s.w (b x - a (A.panel s)) ≤ s.w D) :
    ∃ f ∈ A.L (e+k), (∀ i, f - a i ∈ i.W * ⌜D⌝) ∧
      ∀ x, ∀ w ∈ beams q x.R, w (f - b x) ≤ w D * weight q w k := by
  let target (w : AV X) (g : X) : Prop :=
    (∃ r : Seat q, r.w = w ∧ g = b (A.land r)) ∨
    (∃ s : Sail q, s.w = w ∧ g = a (A.panel s))
  have df := (A.mem_L.mp sec).1
  have af := fun i => Panel.tick i |>.le (ha i)
  have landing (r : Seat q) : r.w ∈ beams q (A.land r).R :=
    (A.land r).seat_beam.mpr rfl
  obtain ⟨f,hf,h⟩ := A.joint high sec nz target (by
      rintro _ (⟨r,rfl⟩|⟨s,rfl⟩)
      · exact ⟨_,.inl ⟨r,rfl,rfl⟩⟩
      exact ⟨_,.inr ⟨s,rfl,rfl⟩⟩) (by
      rintro _ _ _ (⟨r,rfl,rfl⟩|⟨s,rfl,rfl⟩)
      · exact bound _ _ (landing r)
      rw [s.weight]; exact (A.tick s).val (ha _)) (by
      intro R M h
      by_cases has : ∃ r : Seat q, R ≤ disk r.w
      · obtain ⟨r,i⟩ := has
        refine ⟨_,bf (A.land r),?_⟩
        rintro _ j _ (⟨t,rfl,rfl⟩|⟨s,rfl,rfl⟩)
        · rw [h.single i j.2]
          have wx := (A.land t).factor.2.2 _ (landing t) k
          rw [sub_self]; mist only [wx]
        rw [s.weight,mul_one]
        exact compat _ _ ⟨s.cut,(h.least i).trans j.2⟩
      obtain ⟨f,hf,k⟩ := A.matchD df nz a af
      refine ⟨f,hf,?_⟩
      rintro _ j _ (⟨r,rfl,rfl⟩|⟨s,rfl,rfl⟩)
      · exact (has ⟨r,j.2⟩).elim
      rw [s.weight,mul_one]; exact k s)
  have sail (s : Sail q) : s.w (f - a (A.panel s)) ≤ s.w D := by
    simpa only [s.weight,mul_one] using h _ s.cut _ (.inr ⟨s,rfl,rfl⟩)
  refine ⟨f,hf,fun i => (i.tick.scale df).mpr
    ⟨sub_mem (A.mem_L.mp hf).1 (af i),by simpa only [i.back] using sail i.sail⟩,
    fun x w wx => ?_⟩
  rcases x.beam_cases wx with ⟨r,rfl,rfl⟩|⟨s,j,rfl⟩
  · exact h _ r.cut _ (.inl ⟨r,rfl,rfl⟩)
  rw [s.weight,← sub_sub_sub_cancel_right f (b x) (a (A.panel s))]
  mist only [sail s,compat x s j]

lemma jets {D d e} (high : e + A.gap ≤ d) (sec : D ∈ A.L e) (nz : D ≠ 0)
    (b : A.Point → X) (hb : ∀ x, b x ∈ x.R)
    (a : A.Panel → X) (ha : ∀ i, a i ∈ i.W)
    (compat : ∀ (x : A.Point) (i : A.Panel), x.R ≤ i.W →
      a i * x.twist ^ d - b x ∈ i.W * ⌜D⌝) :
    ∃ f ∈ A.L d, (∀ x, f * x.twist ^ d - b x ∈ x.R * ⌜D * x.twist ^ e⌝) ∧
      ∀ i, f - a i ∈ i.W * ⌜D⌝ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ d by omega)
  have df := (A.mem_L.mp sec).1
  let c (x : A.Point) := b x / x.twist ^ (e+k)
  have eq (x : A.Point) : b x = c x * x.twist ^ (e+k) :=
    (div_mul_cancel₀ _ (pow_ne_zero _ x.twist_ne)).symm
  obtain ⟨f,hf,h,i⟩ := A.bundle (show A.gap ≤ k by omega) sec nz c
    (fun x => by silk [A.safe,x.twist_mem,x.le (hb x)])
    (fun x w j => by mist only [x.factor.2.2 w j (e+k),x.cuts.bound j (hb x)])
    a ha (by
      intro x s j
      have h := compat x _ ((x.on_panel s).mp j)
      rw [eq x,← sub_mul,← neg_sub,(A.tick s).scale df] at h
      mist only [h.2,x.factor.2.1 s])
  refine ⟨_,hf,fun x => ?_,h⟩
  have ff := (A.mem_L.mp hf).1
  have tf := x.twist_mem
  have val w (j : w ∈ beams q x.R) :
      w (f * x.twist ^ (e+k) - b x) ≤ w (D * x.twist ^ e) := by
    rw [eq x,← sub_mul,pow_add]
    mist only [i x w j,x.factor.2.2 w j k]
  exact x.scale (by silk [A.safe]) (by silk [x.twist_ne])
    (by silk [A.safe,x.le (hb x)])
    (fun _ e => val _ (x.seat_beam.mpr e)) (fun _ j => val _ j)

variable {A}

lemma Point.shut (x : A.Point) : Shut x.R x.m :=
  fun _ h _ e => x.ring.krull_mem x.noeth (FG.self _) h.over (fun i => by silk [e i])

/-- Access the algebraization results. -/
abbrev fabric (A : Page q) : Fabric X A.Point A.Panel where
  K := A.F
  z := A.z
  W := Panel.W
  R := Point.R
  m := Point.m
  t := Point.twist
  L := A.L
  gap := A.gap
  safe := A.safe
  nz := A.nz
  existsV := inferInstance
  finiteV := inferInstance
  wle i := i.tick.le
  vertical i := i.tick.ring
  wroot i := i.tick.root
  separated i := i.tick.separated
  weak := A.weak
  point := Point.ring
  rle := Point.le
  rz := Point.z
  rroot x _ h _ p := x.cuts.cancel_pow p h
  shut := Point.shut
  detect := Point.detect _
  rt x := x.factor.1
  wt := Point.twist_unit
  mem := A.twisted
  clear := A.clearing
  thick := A.complete
  jet := A.jets

/-- A small but important manifestation of connectedness.
If we do not see any crossings between components on a page, then it
has just one component. -/
lemma connected (A : Page q)
    (h : ∀ (x : A.Point) s u, x.On s → x.On u → A.panel s = A.panel u) :
    Subsingleton A.Panel := by
  refine ⟨A.fabric.connected (fun x i j a b => ?_)⟩
  simpa only [i.back,j.back] using h x _ _ ((x.on_sail i).mpr a) ((x.on_sail j).mpr b)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber

module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Roof

/-!
# Points of a page

By a point we mean the specialization of a horizontal place (`Seat`).
We won't need all maximal ideals. A point will be given by its local ring,
a localization of a chart ring. The key to all the compatibility is an
intrinsic characterization:

* First consider any local ring read off from the page by cuts, with
  at least one of t, 1/t regular (here t is our axis).
* For a seat r, the ring of its point is characterized as the smallest of
  these local rings on which r is bounded.
* If r and s are bounded on the same such local ring then their points
  coincide (immediate from minimality applied twice each way).

In particular seats never fail to give points. They also work tolerably
well when comparing different pages.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable {t : X}

variable [FiberAPI]

lemma tip_integral {c} (h : c ∈ tips (plinth q)) :
    c ∈ snow q ∧ v q c ≤ 1 := by
  refine ⟨Passive.tips_mem (pedestal q) (roots_away (tame_plinth q)) h,?_⟩
  by_cases n : c = 0
  · simp [n]
  simpa only [sub_zero] using (Passive.tips_diff (pedestal q) (reduces q)
    (tame_plinth q) h (Passive.tips_zero (pedestal q)) n).le

lemma BaseParam.forms (p : BaseParam q t) :
    t = (axis q)⁻¹ ∨ ∃ c ∈ snow q, v q c ≤ 1 ∧ t = axis q - constX c :=
  p.imp_right fun ⟨_,h,e⟩ => ⟨_,(tip_integral h).1,(tip_integral h).2,e⟩

lemma Seat.param (r : Seat q) : ∃ t, BaseParam q t ∧ t ∈ r.D := by
  rcases r.either (axis q) with h | h
  · exact ⟨_,axis_param q,h⟩
  exact ⟨_,inverse_axis q,r.ring.pocket.le h⟩

namespace Page

variable {A : Page q} {R M : Span X} {r s : Seat q}

structure Reads (A : Page q) (R M : Span X) : Prop where
  ring : Local R M
  pair : axis q ∈ R ∨ (axis q)⁻¹ ∈ R
  cuts : Cuts (beams q R) A.F R

namespace Reads

variable (h : A.Reads R M)
include h

lemma constants : A.O ≤ R :=
  fun _ x => h.cuts.mem.mpr ⟨A.O_le x,fun _ b => sky_const b.1 _ x⟩

lemma specialize (i : R ≤ disk r.w) : M ≤ r.P :=
  r.specialize h.ring h.constants i

lemma captures (i : R ≤ disk r.w) (p : BaseParam q t) (td : t ∈ r.D) :
    t ∈ R := by
  have spe := h.specialize i
  have pair := h.pair
  have rng := h.ring
  have nz := (axis_param q).ne
  have d := r.ring
  rcases p.forms with e | ⟨c,cx,cv,e⟩
  · subst t
    silk
  subst t
  silk [r.Dconst.mpr cv,h.constants (A.snowO cx cv),inv_inv (axis q)]

lemma chart_le (tR : t ∈ R) : A.B t ≤ R :=
  fun _ b => h.cuts.mem.mpr ⟨A.B_le _ b,fun _ w =>
    (A.mem_B.mp b).2 _ ⟨w.1,h.cuts.bound w tR⟩⟩

end Reads

lemma reads_loc (p : BaseParam q t) {I} (g : PrimeAt (A.B t) I) :
    A.Reads (loc (A.B t) I) (loc (A.B t) I * I) where
  ring := g.local_loc
  cuts := A.cuts_beams (fun _ w => w.1.1) ((A.cutsB p).loc g)
  pair := by
    rcases p.forms with e | ⟨c,h,k,e⟩
    · exact .inr (g.le_loc (show (axis q)⁻¹ ∈ A.B t by rw [← e]; exact A.t_B p))
    refine .inl (g.le_loc ?_)
    silk [A.t_B p,A.O_B t (A.snowO h k)]

/-- The points we work with. -/
structure Point (A : Page q) where
  R : Span X
  m : Span X
  reads : A.Reads R m
  spec : ∃ r : Seat q, R ≤ disk r.w ∧
    ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → R ≤ S

namespace Point

variable {x y : A.Point}

omit [FiberAPI] in
lemma ring (x : A.Point) : Local x.R x.m := x.reads.ring

omit [FiberAPI] in
@[ext] lemma ext (e : x.R = y.R) : x = y := by
  have x' := e ▸ x.ring
  have y' := y.ring
  have d := le_antisymm (y'.closed x'.pocket x'.proper) (x'.closed y'.pocket y'.proper)
  cases x; cases y; cases e; cases d; rfl

omit [FiberAPI] in
lemma eq (h : x.R ≤ y.R) : x = y := by
  obtain ⟨_,i,g⟩ := y.spec
  exact ext (le_antisymm h (g x.reads (h.trans i)))

end Point

lemma center_prime (A : Page q) (p : BaseParam q t) (td : t ∈ r.D) :
    PrimeAt (A.B t) (A.B t ⊓ r.P) :=
  r.ring.prime.contract (A.boxB _) (A.seatB p td)

/-- Localize at the center picked out by r. -/
lemma localized (A : Page q) (p : BaseParam q t) (td : t ∈ r.D) :
    ∃ x : A.Point, x.R = loc (A.B t) (A.B t ⊓ r.P) ∧
      x.R ≤ r.D ∧ x.R ≤ disk r.w ∧
      ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → x.R ≤ S := by
  let L := loc (A.B t) (A.B t ⊓ r.P)
  have g := A.center_prime p td
  have d : L ≤ r.D := (g.loc_le_local r.ring).mpr ⟨A.seatB p td,le_rfl⟩
  have i : L ≤ disk r.w :=
    fun _ h => (mem_disk r.na).mpr (r.bound (d h))
  have least : ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → L ≤ S :=
    fun _ _ b j => (g.loc_le_local b.ring).mpr
      ⟨b.chart_le (b.captures j p td),inf_le_inf le_rfl (b.specialize j)⟩
  exact ⟨⟨_,_,reads_loc p g,r,i,least⟩,rfl,d,i,least⟩

lemma landing (A : Page q) (r : Seat q) :
    ∃ x : A.Point, x.R ≤ r.D ∧ x.R ≤ disk r.w ∧
      ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → x.R ≤ S := by

  obtain ⟨_,p,td⟩ := r.param
  obtain ⟨x,_,h⟩ := A.localized p td
  exact ⟨x,h⟩

/-- Point given by a horizontal seat. -/
def land (A : Page q) (r : Seat q) := stopDelta (A.landing r).choose

lemma land_spec (A : Page q) (r : Seat q) :
    (A.land r).R ≤ r.D ∧ (A.land r).R ≤ disk r.w ∧
      ∀ ⦃S N⦄, A.Reads S N → S ≤ disk r.w → (A.land r).R ≤ S := by
  rw [land,stopDelta_eq]; exact (A.landing r).choose_spec

lemma land_D (A : Page q) (r : Seat q) : (A.land r).R ≤ r.D := (A.land_spec r).1

lemma land_i (A : Page q) (r : Seat q) : (A.land r).R ≤ disk r.w := (A.land_spec r).2.1

lemma land_P (A : Page q) (r : Seat q) : (A.land r).m ≤ r.P :=
  (A.land r).reads.specialize (A.land_i r)

lemma Reads.least (h : A.Reads R M) (i : R ≤ disk r.w) : (A.land r).R ≤ R :=
  (A.land_spec r).2.2 h i

lemma land_eq {x : A.Point} (i : x.R ≤ disk r.w) : A.land r = x :=
  Point.eq (x.reads.least i)

lemma Reads.single (h : A.Reads R M) (i : R ≤ disk r.w) (j : R ≤ disk s.w) :
    A.land r = A.land s := land_eq ((h.least j).trans i)

lemma land_loc (A : Page q) (p : BaseParam q t) (td : t ∈ r.D) :
    (A.land r).R = loc (A.B t) (A.B t ⊓ r.P) := by
  obtain ⟨x,e,_,i,_⟩ := A.localized p td
  rw [land_eq i]
  exact e

lemma land_mem (A : Page q) (p : BaseParam q t) :
    t ∈ (A.land r).R ↔ t ∈ r.D :=
  ⟨fun h => A.land_D r h, (A.land r).reads.captures (A.land_i r) p⟩

lemma land_m (A : Page q) (r : Seat q) {f} (h : f ∈ (A.land r).R) :
    f ∈ (A.land r).m ↔ f ∈ r.P := by
  silk [A.land_P r,A.land_D r,(A.land r).ring,r.ring,f⁻¹]

lemma mono_land {B : Page q} (h : A ≤ B) (r : Seat q) :
    (A.land r).R ≤ (B.land r).R := by
  obtain ⟨_,p,td⟩ := r.param
  rw [A.land_loc p td]
  exact ((A.center_prime p td).loc_le_local (B.land r).ring).mpr
    ⟨(mono_B h _).trans ((B.land r).reads.chart_le ((B.land_mem p).mpr td)),
      inf_le_inf le_rfl (B.land_P r)⟩

lemma mono_m {B : Page q} (h : A ≤ B) (r : Seat q) :
    (A.land r).m ≤ (B.land r).m :=
  fun _ f => (B.land_m r (mono_land h r ((A.land r).ring.pocket.le f))).mpr (A.land_P r f)

namespace Point

variable (x : A.Point) {f : X}

def seat := stopDelta x.spec.choose

lemma lands : A.land x.seat = x := by
  apply land_eq
  rw [seat,stopDelta_eq]
  exact x.spec.choose_spec.1

lemma refines : x.R ≤ x.seat.D := by
  simpa only [x.lands] using A.land_D x.seat

lemma center : x.R ⊓ x.seat.P = x.m := by
  have k := A.land_P x.seat
  rw [x.lands] at k
  apply le_antisymm
  · intro f
    silk [x.refines,x.ring,x.seat.ring,f⁻¹]
  silk [x.ring]

omit [FiberAPI] in
lemma cuts : Cuts (beams q x.R) A.F x.R := x.reads.cuts

omit [FiberAPI] in
lemma le : x.R ≤ A.F := x.cuts.le

lemma constants : A.O ≤ x.R := x.reads.constants

lemma z : A.z ∈ x.m := by
  rw [← x.center,Span.mem_inf]
  exact ⟨x.constants A.integers.rz,x.seat.zP _⟩

lemma kit : Local x.R x.m ∧ A.z ≠ 0 ∧ A.z ∈ x.m ∧
    A.O ≤ x.R ∧ x.R ≤ A.F ∧ Box A.O ∧ Safe A.F :=
  ⟨x.ring,A.nz,x.z,x.constants,x.le,A.boxO,A.safe⟩

lemma chart_le (h : t ∈ x.R) : A.B t ≤ x.R := x.reads.chart_le h

lemma chart : ∃ t, BaseParam q t ∧ t ∈ x.R :=
  x.reads.pair.elim (fun h => ⟨_,axis_param q,h⟩) (fun h => ⟨_,inverse_axis q,h⟩)

lemma prime (h : t ∈ x.R) : PrimeAt (A.B t) (A.B t ⊓ x.m) :=
  x.ring.prime.contract (A.boxB _) (x.chart_le h)

lemma localize (p : BaseParam q t) (h : t ∈ x.R) :
    x.R = loc (A.B t) (A.B t ⊓ x.m) := by
  have e := A.land_loc p (x.refines h)
  have k : A.B t ⊓ x.seat.P = A.B t ⊓ x.m := by rw [← x.center]; silk [x.chart_le h]
  rwa [x.lands,k] at e

lemma den (p : BaseParam q t) (h : t ∈ x.R) (hf : f ∈ x.R) :
    ∃ d ∈ A.B t, d ∉ x.m ∧ d*f ∈ A.B t := by
  rw [x.localize p h,(x.prime h).mem_loc] at hf
  obtain ⟨d,b,n,c⟩ := hf
  exact ⟨_,b,by silk,c⟩

lemma noeth : Noeth x.R x.R := by
  obtain ⟨_,p,h⟩ := x.chart
  rw [x.localize p h]
  exact (A.noethB p).loc_self (x.prime h)

lemma integral {c} (h : c ∈ snow q) (s : v q c ≤ 1) : constX c ∈ x.R :=
  x.constants (A.snowO h s)

lemma residue (hf : f ∈ x.R) :
    ∃ c ∈ snow q, v q c ≤ 1 ∧ f - constX c ∈ x.m := by
  obtain ⟨c,h,s,e⟩ := x.seat.residue (x.refines hf)
  rw [← x.center]
  exact ⟨_,h,s,by silk [x.integral h s]⟩

lemma const_small {c} (h : c ∈ A.K) : constX c ∈ x.m ↔ v q c < 1 := by
  rw [← x.center,Span.mem_inf,x.seat.Pconst]
  exact and_iff_right_of_imp (fun g => x.constants (A.integral h g.le))

/-- On the component s. -/
def On (s : Sail q) : Prop := s.w ∈ beams q x.R

omit [FiberAPI] in
lemma on_panel (s) : x.On s ↔ x.R ≤ (A.panel s).W := by
  rw [On,beams,Set.mem_ofPred, and_iff_right s.cut,A.panel_W]
  silk [x.le]

omit [FiberAPI] in
lemma on_sail (i : A.Panel) : x.On i.sail ↔ x.R ≤ i.W := by
  rw [x.on_panel,i.back]

lemma seat_beam : r.w ∈ beams q x.R ↔ A.land r = x :=
  ⟨fun h => land_eq h.2, fun e => e ▸ (show r.w ∈ beams q (A.land r).R from
    ⟨r.cut,A.land_i r⟩)⟩

lemma beam_cases {w} (hw : w ∈ beams q x.R) :
    (∃ r, A.land r = x ∧ r.w = w) ∨ (∃ s, x.On s ∧ s.w = w) := by
  rcases hw.1 with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact .inl ⟨_,x.seat_beam.mp hw,rfl⟩
  exact .inr ⟨_,hw,rfl⟩

lemma mem (hf : f ∈ A.F)
    (h : ∀ r, A.land r = x → r.w f ≤ 1) (k : ∀ s, x.On s → s.w f ≤ 1) :
    f ∈ x.R := by
  refine x.cuts.mem.mpr ⟨hf,fun w hw => ?_⟩
  rcases x.beam_cases hw with ⟨_,e,rfl⟩|⟨_,e,rfl⟩
  · exact h _ e
  exact k _ e

lemma small (hm : f ∈ x.m) : ∃ w ∈ beams q x.R, w f < 1 := by
  by_contra! k
  have n : f ≠ 0 := by mist only [k _ (x.seat_beam.mpr x.lands)]
  have r := x.ring.pocket.le hm
  have := x.cuts.unit_iff.mpr ⟨n,x.le r,fun _ h => (x.cuts.bound h r).antisymm (k _ h)⟩
  silk [x.ring]

omit [FiberAPI] in
lemma small_mem {w} (hw : w ∈ beams q x.R) (hf : f ∈ x.R) (h : w f < 1) : f ∈ x.m := by
  by_contra n
  exact h.ne (x.cuts.unit hw (by silk [x.ring]))

lemma exists_on : ∃ s, x.On s := by
  obtain ⟨w,h,k⟩ := x.small x.z
  rcases x.beam_cases h with ⟨r,_,rfl⟩|⟨_,e,rfl⟩
  · exact (k.ne (r.z _)).elim
  exact ⟨_,e⟩

lemma sheet : Sheet (beams q x.R) A.F x.R x.m where
  cuts := x.cuts
  noeth := x.noeth
  point := x.ring
  below w h := by
    rcases x.beam_cases h with ⟨r,_,rfl⟩|⟨s,_,rfl⟩
    · exact ⟨_,x.z,r.z _⟩
    obtain ⟨t,p,k⟩ := x.chart
    obtain ⟨c,hc,b,e⟩ := x.residue k
    exact ⟨_,e, (x.cuts.bound h (x.ring.pocket.le e)).antisymm ((p.crisp s).lower c)⟩

lemma scale {g} (hg : g ∈ A.F) (n : g ≠ 0) (hf : f ∈ A.F)
    (h : ∀ r, A.land r = x → r.w f ≤ r.w g) (k : ∀ s, x.On s → s.w f ≤ s.w g) :
    f ∈ x.R * ⌜g⌝ := by
  have : f / g ∈ x.R :=
    x.mem (by silk [A.safe])
      (fun _ e => by mist only [h _ e,n]) (fun _ e => by mist only [k _ e,n])
  silk

lemma detect (n : ℕ) (hf : f ∈ x.R)
    (h : ∀ i : A.Panel, x.R ≤ i.W → f ∈ i.W * ⌜A.z ^ n⌝) :
    f ∈ x.R * ⌜A.z ^ n⌝ := by
  have zf := A.safe.box.pow_mem A.zf n
  refine x.scale zf (pow_ne_zero _ A.nz) (x.le hf)
    (fun r e => ?_) (fun s e => ?_)
  · rw [map_pow,r.z,one_pow]
    exact x.cuts.bound (x.seat_beam.mpr e) hf
  exact (((A.tick s).scale zf).mp (h _ ((x.on_panel s).mp e))).2

end Point

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber

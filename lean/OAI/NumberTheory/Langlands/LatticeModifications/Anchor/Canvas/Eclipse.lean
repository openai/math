module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Canvas
import OAI.NumberTheory.Langlands.LatticeModifications.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Coil
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Responding to a guard

The moon derived from a halo allows the shade estimate on this canvas.
Using simultaneous remark-and-blur, the low output from that estimate
can be read at the two specified spots of a stall.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open Tags.String FieldSetup Scope

variable {n : Bower l a} {m : Mode n}

open Gale MGL Quake

variable {b : Banner l a} {v : n.nest.Spinner}
  {V : Venue l (fun _ => a)} {Z : Finset ℕ}

namespace Canvas

variable (r : Canvas b V Z)

variable (v) in
def fan : Fan V Z v.rig (tone v (V.tag b.x)) :=
  fun k s => (r.eye k s).equiv.trans (v.e _)

variable (v)

lemma spun (k s) : Spin (1 + v.n) (r.fan v k s) :=
  (Spin.same _).trans (v.spin _)

variable (o : Badge → Offset S.n F) (g : Offset S.n F)

def feed (d : House S) (j : l.J) (x y : v.rig.String (tone v (V.tag b.x))) :=
  (r.paint o g d ((v.e _).symm x) ((v.e _).symm y)).remark (fun _ => j)

def lantern (u : V.Pose Z → ℝ) : v.rig.Moon (tone v (V.tag b.x)) :=
  fun d j x y => u (r.feed v o g d j x y)

lemma feed_turn (d j x y) :
    r.feed v o g d j (v.e _ x) (v.e _ y) = (r.paint o g d x y).remark (fun _ => j) := by
  simp only [feed, Equiv.symm_apply_apply]

private lemma fan_feed (d j x y k s) :
    r.fan v k s (((r.feed v o g d j x y).pair k).string s) =
      (v.rig.cue _).shift j (if k = r.X then x else y) := by
  have t := ((r.spun v k s).braid 0)
  rw [feed, Venue.Pose.pair_remark, Pair.remark_string, t.shift]
  refine congrArg _ ?_
  rw [fan, Equiv.trans_apply, r.scan_side]
  have w := r.fits_paint o g d ((v.e _).symm x) ((v.e _).symm y)
  rcases r.which k with rfl|rfl
  · rw [w.left,Equiv.apply_symm_apply,ite_eq_left rfl]
  · rw [w.right,Equiv.apply_symm_apply,ite_eq_right r.apart.symm]

variable [HaveLocale]

private lemma feed_shift (d i x y j) :
    r.feed v o g (l.view d (1,j,1)) (i*j)
      ((v.rig.cue _).shift j⁻¹ x) ((v.rig.cue _).shift j⁻¹ y) =
    r.feed v o g d i x y := by
  let z := V.tag b.x
  have shift := ((v.spin z).symm.braid 0).shift j⁻¹
  rw [feed, shift, shift]
  have m := r.mark o g d ((v.e z).symm x) ((v.e z).symm y) j⁻¹
  rw [pairShift,inv_inv] at m
  rw [m, ← Venue.Pose.remark_mul, feed]
  exact congrArg _ (funext fun _ => mul_inv_cancel_right i j)

variable {v o g}
variable {N k : ℕ} {u : V.Pose Z → ℝ} {allow : Set (V.Pose Z)}
  {R C : ℝ}

def Admits (v : n.nest.Spinner) (N k : ℕ) (g : Offset S.n F) : Prop :=
  k + v.n ≤ N ∧ ∀ d ∈ S.levels k, bend d g ∈ S.levels N

def Receive (allow : Set (V.Pose Z)) (o : Badge → Offset S.n F) (N : ℕ) : Prop :=
  ∀ (P : V.Pose Z), P.Tier N → P.offset = o → ∀ j, P.remark j ∈ allow

omit [HaveLocale] in
private lemma allowed (h : Receive allow o N) (ad : Admits v N k g)
    {d} (hd : d ∈ S.levels k) (j)
    {x y : v.rig.String (tone v (V.tag b.x))} (hx : x.Bounded k) (hy : y.Bounded k) :
    r.feed v o g d j x y ∈ allow := by
  have lift := (v.spin (V.tag b.x)).symm.braid 0
  have le := ad.1
  exact h _ (r.tier o (S.levels.subset (by omega) hd) (ad.2 _ hd)
    ((lift.bounded hx).weaken (by exact_mod_cast le))
    ((lift.bounded hy).weaken (by exact_mod_cast le)))
    (r.fits_paint ..).offset _

omit [HaveLocale] in
private lemma feed_offset (d j x y) :
    (r.feed v o g d j x y).offset = o := (r.fits_paint ..).offset

private lemma feed_label (d j x y x' y') :
    (r.feed v o g d j x y).label = (r.feed v o g d j x' y').label := by
  rw [feed, feed, ← r.mark, ← r.mark]
  exact r.labels ..

private lemma good (h : Receive allow o N) (ad : Admits v N k g)
    (halo : Halo (r.fan v) allow R C N u) (hr : 0 < R)
    {M : ℝ} (bound : ∀ P ∈ allow, u P ∈ Set.Icc 0 M) :
    (r.lantern v o g u).Good k R C M := by
  refine ⟨hr,
    fun {_} hd j {_ _} hx hy => bound _ (r.allowed h ad hd j hx hy),
    fun d i x y j => congrArg u (r.feed_shift ..),?_⟩
  intro d hd j X cost hb x y px py hx hy
  refine halo X cost hb (fun t => r.feed v o g d j (x t) (y t))
    (fun _ _ => r.feed_label ..)
    (fun _ _ => (r.feed_offset ..).trans (r.feed_offset ..).symm)
    (fun t => r.allowed h ad hd j (hx t) (hy t)) ?_
  intro i s
  simp only [fan_feed]
  apply loop_shift
  have le : k ≤ N := le_trans (Nat.le_add_right ..) ad.1
  have widen {x : X.Pt → v.rig.String (tone v (V.tag b.x))}
      (l : Rig.Loop X k cost x) : Rig.Loop X N cost x := by
    rcases l with l|⟨p,h,e⟩
    · exact .inl l
    exact .inr ⟨p,h.mono le_rfl le,e⟩
  rcases eq_or_ne i r.X with e|e
  · simpa [e] using widen px
  · simpa [e] using widen py

variable {rain : V.Pose Z → ℝ}

def Invariant (rain : V.Pose Z → ℝ) : Prop :=
  ∀ P P' j, P.Tilt P' j → rain P = rain P'

private lemma marked (inv : Invariant rain) (o g d x y j) :
    rain (r.paint o g d x y) = rain ((r.paint o g d x y).remark (fun _ => j)) := by
  rw [← r.mark]
  have e := r.tilt o g d x y j⁻¹ 1
  rw [inv_inv] at e
  exact inv _ _ _ e

variable {j j' t A : ℝ}

lemma reply (s : Shade b m v j j' t C A)
    (tim : m.OK s.sketch.H (V.tag b.x))
    {P : V.Pose Z} (tier : P.Tier k)
    (link : (P.pair r.X).Link (P.pair r.Y) b.w t g)
    (h : Receive allow P.offset N)
    (ad : Admits v N (s.E (k + v.n)) g)
    (halo : Halo (r.fan v) allow R C N u) (hr : 0 < R)
    (bound : ∀ P ∈ allow, u P ∈ Set.Icc 0 (s.D*A))
    (lower : ∀ P ∈ allow, rain P ≤ u P)
    (inv : Invariant rain)
    (cheap : u P < j*t) :
    ∃ c ∈ s.sketch.list, ∃ e ∈ S.levels (s.E (k + v.n)),
      ∀ (port : Portico S) (center : b.Center V) y, y ∈ center →
        ∀ a ∈ port.U, a*g ∈ port.V →
        ∀ i w, e = l.view port.d (a,i,w) →
        Synch s.sketch.H (c (V.tag b.x)) ((V.quake b.x).shift i⁻¹ y) →
        ∃ P' : V.Pose Z, P'.offset = P.offset ∧
          r.Lights port center s.D P' ∧ rain P' < j'*s.D := by
  have gm := r.good h ad halo hr bound
  have d := (S.levels.subset (Nat.le_add_right k v.n)) (tier r.X).label
  have bx := ((v.spin (V.tag b.x)).braid 0).bounded ((tier r.X).bound false)
  rw [← Int.natCast_add] at bx
  obtain ⟨x,close,eq⟩ := r.decompose link
  obtain ⟨c,hc,e,he,found⟩ :=
    s.cast tim _ gm d _ _ bx close (by
      erw [lantern, feed_turn, eq]
      change u (P.remark 1) < _
      rwa [Venue.Pose.remark_one])
  refine ⟨c,hc,e,he,?_⟩
  intro port center y hy a ha hg i w e' near
  obtain ⟨x₁,x₂,h₁,h₂,s₁,s₂,k,junk⟩ := found _ near
  have ra := (lower _ (r.allowed h ad he k h₁ h₂)).trans_lt junk
  rw [r.feed_turn, ← r.marked inv] at ra
  have lab : l.view (port.addr a) (1,i,w) = e :=
    (sight ..).trans e'.symm
  let x₁' := (V.quake b.x).shift i x₁
  let x₂' := (V.quake b.x).shift i x₂
  have un (x : (V.quake b.x).String false) :
      (V.quake b.x).shift i⁻¹ ((V.quake b.x).shift i x) = x := by
    rw [← shift_mul,inv_mul_cancel,shift_one]
  refine ⟨r.paint P.offset g (port.addr a) x₁' x₂', (r.fits_paint ..).offset,
    r.lights _ hy ha hg ?_ ?_, ?_⟩
  · rw [← Rig.Moon.seal_shift i⁻¹, un]; exact s₁
  · rw [← Rig.Moon.seal_shift i⁻¹, un]; exact s₂
  · rw [inv _ _ _ (r.tilt _ _ _ _ _ i w),lab,un,un]
    exact ra

lemma admits (v : n.nest.Spinner) (Ω : Plaque S) (k B : ℕ) :
    ∃ N ≥ B, ∀ g ∈ Ω, Admits v N k g := by
  let := l.action
  have cb : Continuous (Function.uncurry (bend (S := S))) := l.geometry_OK.continuous_shift
  obtain ⟨N,h⟩ := S.levels.exists_superset_of_isCompact
    (((S.levels.isCompact k).prod Ω.isJordan.compact).image cb)
  refine ⟨k + v.n + N + B, by omega, fun g hg => ⟨by omega, ?_⟩⟩
  intro d hd
  apply S.levels.subset (show N ≤ _ by omega)
  exact h ⟨⟨d,g⟩,⟨hd,subset_closure hg⟩,rfl⟩

end Canvas
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications

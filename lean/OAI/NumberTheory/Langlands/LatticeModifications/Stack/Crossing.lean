module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Mooring
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Revision
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Remark
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Return crossings

The stable request clause is phrased directly in plaque coordinates.
Here is a stronger variant for CM. After requesting precision, it suffices
also to meet this precision and have address origins close to the marked
ones, year-by-year.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Set Anchor Filter _root_.Topology MGL
open Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {b : Banner l a} {n : Bower l a} {m : Mode n} {Ω : Plaque S}
  {I : Type} {v : I → Venue l (fun _ => a)}

/-- `d` are marked address origins. `d'` are the actual address origins,
`c` actual centers (thresholds and underlying year tags hidden).
`Rectified` says they give a revision with identical point tests up
to the indicated remarking relation. -/
def Rectified (k : Card b m Ω) (U : UFrame I)
    (d : k.requests → AutoSpace S.n F) (d' : k.requests → I → AutoSpace S.n F)
    (c : k.requests → b.Centers v) : Prop :=
  ∃ c₀ : k.requests → b.Centers v, ∃ g, ∃ r : Revision k U d c₀ g, ∀ j, ∀ᶠ i in U.f,
    let P := j.1.port (d' j i)
    let Q : Portico S := ⟨(r.stall j).port.d,r.left j i,r.right j i⟩
    ∃ w u, Remark.Splice w u (b.left P (c j)) (b.left Q (c₀ j)) i ∧
      Remark.Splice w u (b.right P (c j)) (b.right Q (c₀ j)) i

abbrev turn {z : S.Timbre p} := (⟨a,z⟩ : l.Quake).shift (s := false)

private lemma move_turn {t u : S.Timbre p} (h : t = u) (x : Option (Banner.Days l a t)) (g) :
    Banner.move h (x.map (turn g)) = (Banner.move h x).map (turn g) := by
  cases h; rfl

private lemma center_turn {b : Banner l a} (v) (x : b.Center v) (g) :
    b.centerZ v (x.map (turn g)) = (b.centerZ v x).map (turn g) := by
  by_cases h : b.Same v
  · rw [b.centerZ_eq v h, b.centerZ_eq v h]
    exact move_turn h x g
  · simp [Banner.centerZ,h]

def Turns (l : S.Scope p) (a : S.QuakeShape) : Prop :=
  ∀ z (x : Banner.Days l a z) (H : ℝ),
    ∀ᶠ g in 𝓝 (1 : l.J), Synch H x (turn g x)

variable [HaveLocale]

private lemma slides (d) (f : l.Window) (U V : Plaque S) (x) :
    (Portico.mk d U V).addr (f.1*x) =
      l.view ((Portico.mk (l.view d f) U V).addr x) (1,f.2⁻¹) := by
  let := l.action
  change l.geometry.shift d _ =
    l.geometry.view (l.geometry.shift (l.geometry.view d _) _) _
  rw [← l.geometry_OK.as_shift, ← l.geometry_OK.as_shift, l.geometry_OK.act, l.geometry_OK.act]
  congr 1
  ext <;> simp

private lemma normalize {k : Card b m Ω} {U : UFrame I}
    {d d'} (f : k.requests → I → l.Window)
    (addr : ∀ j, ∀ᶠ i in U.f, d' j i = l.view (d j) (f j i))
    {c : k.requests → b.Centers v}
    (r : Revision k U d (fun j i => (c j i).map (turn (f j i).2.1)) (fun j i => (f j i).1)) :
    Rectified k U d d' c := by
  refine ⟨_,_,r,fun j => ?_⟩
  filter_upwards [addr j, r.returned j] with i hi ret
  obtain ⟨u,lu,ru,act⟩ := ret.1
  dsimp only
  rw [hi]
  let w : l.Window := (1,(f j i).2⁻¹)
  have ad (x) := (act x).symm.trans (slides _ _ _ _ x)
  have eq : w.2.1⁻¹ = (f j i).2.1 := by simp [w]
  refine ⟨w,u,⟨rfl,rfl,lu,ad, by rw [eq]; rfl⟩,rfl,rfl,ru,ad,?_⟩
  rw [eq]
  exact center_turn _ _ _

/-- Meeting CM precision, year origins in fixed requested neighborhoods
of chosen marks => the very same plaque requests, as point tests up to
remarking, come from a revision. -/
theorem Stable.crossing (turns : Turns l a)
    {k : Card b m Ω} (st : Stable k) {z} (hz : z ∈ m.light)
    (d : k.requests → AutoSpace S.n F) (hd : ∀ j, d j ∈ j.1.origins) :
    ∃ O : k.requests → Set (AutoSpace S.n F), (∀ j, O j ∈ 𝓝 (d j) ∧ O j ⊆ j.1.origins) ∧
      ∀ {I : Type} {v : I → Venue l (fun _ => a)} (U : UFrame I),
        b.Timed m k.H U v →
        ∀ c : k.requests → b.Centers v, Meets k U c →
        ∀ d', (∀ j, ∀ᶠ i in U.f, d' j i ∈ O j) → Rectified k U d d' c := by
  classical
  obtain ⟨B,hB,revisor⟩ := st d hd
  let frame (j : k.requests) : Set l.Window := {w | w.1 ∈ B ∧
    Synch k.H (j.1.target z) (turn w.2.1 (j.1.target z))}
  refine ⟨fun j => l.view (d j) '' frame j ∩ j.1.origins,
    fun j => ⟨inter_mem ?_ (j.1.isOpen.mem_nhds (hd j)), inter_subset_right⟩, ?_⟩
  · let := l.action
    have h : frame j ∈ 𝓝 1 :=
      inter_mem (continuous_fst.continuousAt hB)
        ((continuous_snd.fst.continuousAt (x := (1 : l.Window))).eventually (turns z (j.1.target z) k.H))
    have s := (l.geometry_OK.openMap (d j)).image_mem_nhds h
    rw [l.geometry_OK.view_one] at s
    exact s
  intro I v U ht c hc d' hd'
  have lift (j) : ∃ f : I → l.Window, ∀ᶠ i in U.f, f i ∈ frame j ∧ d' j i = l.view (d j) (f i) := by
    refine ⟨fun i =>
      if h : d' j i ∈ l.view (d j) '' frame j then h.choose else 1, ?_⟩
    filter_upwards [hd' j] with i hi
    rw [dite_eq_left hi.1]
    exact ⟨hi.1.choose_spec.1,hi.1.choose_spec.2.symm⟩
  choose f hf using lift
  refine normalize f (fun j => (hf j).mono fun _ h => h.2)
    (Classical.choice (revisor U ht _ ?_ _ (fun j => (hf j).mono fun _ h => h.1.1)))
  intro j
  obtain ⟨B,eq,_⟩ := (k.good j j.2).toric (by rw [show m.light = some z from hz]; simp)
  filter_upwards [ht, hf j, hc j] with i t h m
  obtain ⟨x,hx,s⟩ := m
  have cmp : Synch k.H (j.1.target ((v i).tag b.x)) (j.1.target z) := by
    rw [eq]
    exact n.synch (t.2 z hz) B
  have cs := cmp.symm.trans s
  exact ⟨_, Option.mem_map_of_mem _ hx, cmp.trans (h.1.2.trans
    ⟨fun j => (cs.lat j).smul (.refl ..),cs.aux⟩)⟩

/-- For shifts by offsets (CM or otherwise), any revision gives
rectification. -/
lemma Revision.rectify {k : Card b m Ω} {U : UFrame I}
    {d d'} {c : k.requests → b.Centers v} {g}
    (r : Revision k U d c g)
    (addr : ∀ j, ∀ᶠ i in U.f, d' j i = l.view (d j) (g j i, 1)) :
    Rectified k U d d' c := by
  apply normalize (fun j i => (g j i, 1)) addr
  have eq : (fun j i => (c j i).map (turn 1)) = c := by
    funext j i
    cases c j i <;> simp [turn]
  exact (eq.symm ▸ r : Revision k U d (fun j i => (c j i).map (turn 1)) g)

/-- Address origins may be restricted to compacta, compatibly also
with varying addresses by small offsets. -/
lemma origin_basis (l : S.Scope p) (d : AutoSpace S.n F) {O}
    (h : O ∈ 𝓝 d) :
    ∃ K ∈ 𝓝 d, IsCompact K ∧
      ∀ᶠ g in 𝓝 (1 : Offset S.n F), l.view d (g,1) ∈ K ∩ O := by
  let := l.action
  obtain ⟨K,cp,mem⟩ := exists_compact_mem_nhds d
  have c : Continuous (fun g => l.view d (g,1)) :=
    (l.geometry_OK.continuous_view d).comp (continuous_id.prodMk continuous_const)
  refine ⟨K,mem,cp, c.continuousAt ?_⟩
  rw [show l.view d (1,1) = d from l.geometry_OK.view_one d]
  exact inter_mem mem h

section Level
variable {U : UFrame I} {y : ℕ → S.QuakeShape} (r : Station I l y) {j : ℕ}

abbrev here (f : Fleck r.v j) (d : AutoSpace S.n F) :=
  { f with blot := {f.blot with d} }

/-- Point-spots remain moored (single finite budget) for plaques
re-centered arbitrarily over compacta of address origins. -/
lemma quay_here {f : Fleck r.v j} {A : Badges} {x}
    (h : f.FirstLight U x)
    (nw : S.clock.Native p ((y j).order false) f.blot.w)
    (ord : (y j).Ordinary) {u : ℝ} (hu : 0 < u)
    (hj : A.slots = {j}) {K : Set (AutoSpace S.n F)} (hK : IsCompact K) :
    ∃ n, ∀ᶠ i in U.f, ∀ d ∈ K, ∀ P ∈ r.spot A (here r f d) i u, r.Quay A n i P := by
  let := l.action
  obtain ⟨m,hm⟩ := S.levels.exists_superset_of_isCompact
    ((hK.prod f.blot.mask.property.compact).image l.geometry_OK.continuous_shift)
  obtain ⟨n,t⟩ := r.quay_spot h nw ord hu hj
  refine ⟨max m n, ?_⟩
  filter_upwards [t] with i t d hd P hP
  obtain ⟨hj', z,hz,near,a,ha,eq⟩ := hP.1
  let Q := {P with pair := fun z => {(P.pair z) with label := f.blot.addr a}}
  have hit := (t Q ⟨⟨hj',z,hz,near,a,ha,rfl⟩,hP.2⟩).mono (le_max_right m n)
  refine ⟨⟨fun k => ⟨?_,(hit.1.tier k).bound⟩,hP.2⟩,hit.2⟩
  have e : k = ⟨j,hj'⟩ := Subtype.ext (by simpa [hj] using k.2)
  subst k
  exact S.levels.subset (le_max_left ..)
    (hm ⟨(d,a),⟨hd,subset_closure ha⟩,eq⟩)

end Level
end OAI.NumberTheory.Langlands.LatticeModifications.Stack

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter
open scoped Ac

variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}]

namespace Notebook

variable {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]

def Translates (N : Notebook C X) (U : UFrame I) (s t : Ticket X) : Prop :=
  ∀ᶠ i in U.f, ∃ f : X i → X i, ∀ n x, ⟨i,x⟩ ∈ s n →
    ⟨i,f x⟩ ∈ t n ∧ ∀ e, N.cut i e (f x) = N.cut i e x

variable {N : Notebook C X}

private lemma Translates.array {s t : Ticket X} (h : N.Translates U s t)
    {a} (ha : a ∈ N.arrays U s) :
    ∃ b ∈ N.arrays U t, ∀ᶠ i in U.f, ∀ e w, N.bid b i e w = N.bid a i e w := by
  classical
  let good (i : I) (f : X i → X i) := ∀ n x, (⟨i,x⟩ ∈ s n) →
    ⟨i,f x⟩ ∈ t n ∧ ∀ e, N.cut i e (f x) = N.cut i e x
  have all (i) : ∃ f, (∃ f, good i f) → good i f := by
    by_cases p : ∃ f, good i f
    · exact ⟨_,fun _ => p.choose_spec⟩
    · exact ⟨id,fun h => (p h).elim⟩
  choose f hf using all
  obtain ⟨n,c,ha⟩ := ha
  refine ⟨fun i => (a i).image (f i), ⟨n,c,?_⟩, ?_⟩
  · filter_upwards [ha,h] with i ha p
    refine ⟨?_,(mul_le_mul_of_nonneg_right ?_ (N.mass_pos i).le).trans ha.2⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact (hf i p n y (ha.1 _ hy)).1
    · exact_mod_cast Finset.card_image_le
  · filter_upwards [ha,h] with i ha p e w
    unfold bid
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl fun x hx => congrArg _ (hf i p n x (ha.1 _ hx) |>.2 e)

lemma Occupied.translate {s t : Gauge U → Ticket X} {K r} (h : N.Occupied s K r)
    (f : ∀ g, N.Translates U (s g) (t g))
    (b : ∀ g, N.Translates U (t g) (s g)) :
    N.Occupied t K r := by
  refine ⟨h.size, ?_, ?_⟩
  · intro g a ha ε pos
    obtain ⟨d,hd,e⟩ := (b g).array ha
    filter_upwards [h.covers g d hd ε pos,e] with i hi e x
    rw [← e]
    exact hi x
  · intro g ε pos
    obtain ⟨c,hc,a,ha,gets⟩ := h.attains g ε pos
    obtain ⟨d,hd,e⟩ := (f _).array ha
    refine ⟨c,hc,d,hd,?_⟩
    filter_upwards [gets,e] with i hi e x
    rw [stub,e]
    exact hi x

end Notebook

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {K : LabelKit} {R : RateAtlas K}
  {y : ℕ → S.QuakeShape} {r : Station I l y} {A : Badges} {j : ℕ}
  {f : Fleet R p} {μ : E → f.Single}

abbrev bird (r : Station I l y) (A : Badges) (x : I → Fleck r.v j) (q : ℝ)
    (g : Gauge U) : Ticket (r.poses A) :=
  fun _ => {p | p.2 ∈ r.spot A (x p.1) p.1 (g.w p.1 * q⁻¹)}

variable [ShellAPI]

private lemma bird_splice (hk : l.Kinematics) (hd : l.Detection)
    (ok : ∀ e, (μ e).D.choir.Valid)
    (hr : r.Valid U A) {q} {x z : I → Fleck r.v j}
    (s : ∀ᶠ i in U.f, ∃ w u, Remark.Splice w u (x i) (z i) i)
    (g : Gauge U) :
    (pages r A μ).Translates U (bird r A x q g) (bird r A z q g) := by
  filter_upwards [s, Remark.strict hr] with i h strict
  obtain ⟨w,u,a⟩ := h
  exact ⟨(·.reframe w),fun _ p hp =>
    ⟨a.spot hp,fun e => Station.cut_reframe hk hd a.hw (ok e) r ⊤ A i p strict⟩⟩

/-- Point occupancy unchanged under year-wise remarking. This applies
in particular with `x i` the recut of one fleck at varying masks
(`bird` then agrees with `flit`). -/
lemma occupancy_splice [HaveLocale] (hk : l.Kinematics) (hd : l.Detection)
    (ok : ∀ e, (μ e).D.choir.Valid)
    (hr : r.Valid U A) {q} {x z : I → Fleck r.v j} {P t}
    (s : ∀ᶠ i in U.f, ∃ w u, Remark.Splice w u (x i) (z i) i)
    (h : (pages r A μ).Occupied (U := U) (bird r A x q) P t) :
    (pages r A μ).Occupied (U := U) (bird r A z q) P t :=
  h.translate (bird_splice hk hd ok hr s) (bird_splice hk hd ok hr
    (s.mono fun _ ⟨_,_,a⟩ => ⟨_,_,a.symm⟩))

end OAI.NumberTheory.Langlands.LatticeModifications.Stack

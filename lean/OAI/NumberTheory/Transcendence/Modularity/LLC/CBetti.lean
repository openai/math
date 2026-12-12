module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CPointLinks
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CES
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CPotential
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiParabolic

/-!
# Betti calculation

Identify singular cohomology of the compactified curves with
parabolic classes, evaluated on interior loops.

* 1-cocycles have pullbacks to ℍ with potentials, which we
  normalize at the cusp. Their constant differences give symbols.
* Vanishing on loops means the symbol is a boundary,
  allowing the potentials to be shifted to agree everywhere:
  the cocycle is exact on the curve.
* Conversely starting with a symbol we can choose potentials
  realizing these shifts (using neatness). On high horoballs
  there is no discrepancy (upper shifts vanish), so we can
  descend to local potentials including near cusps. These glue
  into a 1-cocycle by subdivision.

The calculation works with arbitrary coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

abbrev Surface (m : Lvl) := (X m).pt ℂ

open UpperHalfPlane Filter Topology Potential
open Betti hiding eval_d
open Pat hiding Potential diff

variable {m n : Lvl} {R : Type} [CommRing R]
variable {g h k : GLAd} {a b : GLQr} {z w : ℍ}

open Set Complex in
lemma high_join (s : Set ℍ) (hs : s ∈ atImInfty) :
    ∃ z, ∀ᶠ w in atImInfty, JoinedIn s z w := by
  obtain ⟨r,hr⟩ := (atImInfty_mem _).mp hs
  let t := {z : ℍ | max r 1 < z.im}
  have ht : t ∈ atImInfty :=
    (atImInfty_mem _).mpr ⟨_, fun _ h => (lt_add_one _).trans_le h⟩
  have c : IsConnected t := by
    refine ⟨nonempty_of_mem ht, ?_⟩
    apply isEmbedding_coe.isInducing.isPreconnected_image.mp
    have eq : UpperHalfPlane.coe '' t = {z | max r 1 < z.im} :=
      le_antisymm (image_subset_iff.mpr fun _ h => h)
        fun z hz => ⟨⟨z,(zero_lt_one.trans_le (le_max_right ..)).trans hz⟩,hz,rfl⟩
    exact eq.symm ▸ (convex_halfSpace_im_gt _).isPreconnected
  obtain ⟨z,hz,c⟩ := (isOpen_lt continuous_const
    UpperHalfPlane.continuous_im).isConnected_iff_isPathConnected.mp c
  exact ⟨z, (eventually_mem_set.mpr ht).mono fun w hw =>
    (c hw).mono (fun _ h => hr _ ((le_max_left ..).trans h.le))⟩

variable [Model]

def sheet (m) (g : GLAd) : C(ℍ,Surface m) :=
  ⟨_,continuous_point m g⟩

lemma sheet_apply (m g z) : sheet m g z = point m g z := rfl

lemma sheet_map (m g z) : map (sheet m g) (𝓝 z) = 𝓝 (sheet m g z) :=
  (chart m g z).map_nhds_eq

lemma sheet_right (g) (hk : k ∈ K m) : sheet m (g*k) = sheet m g :=
  ContinuousMap.ext fun _ => point_right _ _ hk

def turnPath (ha : a ∈ loop (K m) g) {z} (p : Path z (GLQr.real a • z)) :
    Path (sheet m g z) (sheet m g z) :=
  (p.map (sheet m g).continuous).cast rfl (by
    symm
    calc
      _ = sheet m (GLQr.ad a * g) (GLQr.real a • z) := by
        rw [show GLQr.ad a * g = _ from arr_turn ⟨_,ha⟩, sheet_right _ (Subtype.property _)]
      _ = _ := point_ad ..)

lemma turn_apply (ha : a ∈ loop (K m) g) {z} (p : Path z (GLQr.real a • z)) (t) :
    turnPath ha p t = point m g (p t) := rfl

namespace PotentialCalculation

variable {c : Potential.One (Surface m) R}

structure Gauge (c : Potential.One (Surface m) R) where
  p : Surface m → Surface m → R
  at' (x) : At c (p x) x
  f : GLAd → ℍ → R
  prim (g : GLAd) : pb (sheet m g) c = d (f g)
  tail (g : GLAd) : ∀ᶠ z in atImInfty, f g z =
    p (cusp m g) (point m g z) - p (cusp m g) (cusp m g)

lemma normalized (hc : (cochain R (Surface m)).Cycle c)
    (g) {p} (hp : At c p (cusp m g)) :
    ∃ f, pb (sheet m g) c = d f ∧
      ∀ᶠ z in atImInfty, f z = p (point m g z) - p (cusp m g) := by
  obtain ⟨f,hf⟩ := exists_potential (pb_cycle (sheet m g) hc)
  obtain ⟨U,hU,hp⟩ := hp
  obtain ⟨z,h⟩ := high_join _ ((limit ..) hU)
  refine ⟨fun w => f w + (p (point m g z) - p (cusp m g) - f z),
    hf.trans (d_shift ..).symm,?_⟩
  filter_upwards [h] with w hw
  obtain ⟨a,ha⟩ := hw
  have e : pathEval a (pb (sheet m g) c) = p (point m g w) - p (point m g z) :=
    hp (a.map (sheet m g).continuous) ha
  rw [hf,eval_d,sub_eq_iff_eq_add] at e
  rw [e]
  abel

lemma gauge [AnRegular] (hc : (cochain R (Surface m)).Cycle c) :
    Nonempty (Gauge c) := by
  have := (betti m).1.slc
  choose p hp using local_ex hc
  choose f hf ht using fun g => normalized hc g (hp _)
  exact ⟨p,hp,f,hf,ht⟩

namespace Gauge

variable (P : Gauge c)

def jump (a : GLQr) (g : GLAd) : R :=
  P.f (GLQr.ad a * g) (GLQr.real a • I) - P.f g I

lemma right (g z) (hk : k ∈ K m) :
    P.f (g*k) z = P.f g z := by
  obtain ⟨w,h,h'⟩ := ((P.tail (g*k)).and (P.tail g)).exists
  rw [← sub_eq_zero, Potential.diff (p:=P.f (g*k)) (q:=P.f g)
      (by rw [← P.prim, sheet_right _ hk,P.prim]) w z,
    h,h',point_right _ _ hk,cusp_right _ hk,sub_self]

lemma jump_eq (a g z) :
    P.jump a g = P.f (GLQr.ad a * g) (GLQr.real a • z) - P.f g z := by
  let u : C(ℍ,ℍ) := ⟨_, continuous_const_smul (GLQr.real a)⟩
  apply Potential.diff (p:=P.f (GLQr.ad a * g) ∘ u)
  rw [← pb_d, ← P.prim, ← P.prim]
  change pb ((sheet m _).comp u) c = _
  rw [show (sheet m (GLQr.ad a*g)).comp u = sheet m g from ContinuousMap.ext (fun _ => point_ad ..)]

lemma upper (a g) (ha : a.val 1 0 = 0) :
    P.jump a g = 0 := by
  have h := (G2.mem_B ..).mpr ha
  obtain ⟨z,h₁,h₂⟩ := (((real_high h).eventually (P.tail (GLQr.ad a*g))).and (P.tail g)).exists
  rw [P.jump_eq _ _ z,h₁,h₂,point_ad,cusp_ad _ _ h,sub_self]

def symbol : Scalar (K m) R := by
  refine ⟨fun x => P.jump x.1 x.2, ⟨⟨?_⟩,P.upper⟩,?_⟩
  · intro a b g
    dsimp only
    rw [P.jump_eq a _ (GLQr.real b • I), jump,jump,map_mul,map_mul,mul_smul,mul_assoc]
    abel
  · intro a g k
    change P.jump a (g*k.val) = P.jump a g
    rw [jump, ← mul_assoc,P.right _ _ k.property,P.right _ _ k.property,jump]

lemma formula (ha : a ∈ loop (K m) g) (p : Path z (GLQr.real a • z)) :
    (Scalar.restrict P.symbol).val (a,g) = pathEval (turnPath ha p) c := by
  rw [Scalar.restrict_apply _ ha]
  change P.jump a g = pathEval p (pb (sheet m g) c)
  rw [P.prim, eval_d, P.jump_eq _ _ z, show GLQr.ad a * g = _ from arr_turn ⟨_,ha⟩,
    P.right _ _ (Subtype.property _)]

open MixedTate.Elliptic.MCurve in
lemma near (k : GLAd.K) {Q : Surface m → Prop}
    (ht : ∀ᶠ z in atImInfty, Q (point m k.val z)) (hx : Q (cusp m k.val)) :
    ∀ᶠ x in 𝓝 (cusp m k.val), Q x := by
  have h : ∀ᶠ z in 𝓝[≠] 0, Q (disk m k z) := by
    simpa only [← map_q (n := m.val), eventually_map, disk_q] using ht
  rw [← disk_zero, ← (disk_chart ..).map_nhds_eq, eventually_map]
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  obtain rfl|ne := eq_or_ne z 0
  · rwa [disk_zero]
  · exact hz ne

lemma exact_of_zero [AnRegular] (hc : (cochain R (Surface m)).Cycle c)
    (hz : Scalar.restrict P.symbol = 0) :
    (cochain R (Surface m)).Bdry c := by
  obtain ⟨B,hB,hB',eB⟩ := Scalar.kernel _ hz
  have hex (x : Surface m) : ∃ r,
      (∀ g z, x = point m g z → r = P.f g z - B g) ∧
      (∀ g, x = cusp m g → r = -B g) := by
    by_cases h : x.support ∈ Y m
    · obtain ⟨k,z,rfl⟩ := point_surj h
      refine ⟨P.f k.val z - B k.val, fun g w eq => ?_,fun _ e => (point_ne_cusp _ _ _ _ e).elim⟩
      obtain ⟨a,rfl,j,hj,rfl⟩ := point_eq.mp eq
      have e := congrFun eB (a,k.val)
      change P.jump a k.val = _ at e
      rw [P.jump_eq _ _ z] at e
      rw [P.right _ _ hj,hB _ _ hj]
      exact (sub_eq_sub_iff_sub_eq_sub.mp e).symm
    · obtain ⟨k,rfl⟩ := cusp_surj h
      refine ⟨-B k.val,fun _ _ e => (point_ne_cusp _ _ _ _ e.symm).elim,fun g eq => ?_⟩
      obtain ⟨a,ha,j,hj,rfl⟩ := cusp_eq.mp eq
      rw [hB _ _ hj,hB' _ (mem_upper.mpr ha)]
  choose W hW hW' using hex
  have := (betti m).1.slc
  suffices e : c = d W from e.symm ▸ bdry_d _
  refine eq_d hc fun x => ?_
  by_cases h : x.support ∈ Y m
  · obtain ⟨k,z,rfl⟩ := point_surj h
    refine At.of_map hc _ (sheet_map m k.val z) ?_
    rw [P.prim]
    apply (at_d _ _).change
    simp only [Function.comp_apply, sheet_apply, hW _ _ _ rfl]
    simp
  · obtain ⟨k,rfl⟩ := cusp_surj h
    refine (P.at' _).change (near k ?_ rfl)
    filter_upwards [P.tail k.val] with z hz
    rw [hW _ _ _ rfl,hW' _ _ rfl,hz]
    abel

end Gauge

/-! ## From symbols -/

abbrev Lift := GLAd × ℍ

def proj (m : Lvl) (x : Lift) : Surface m := point m x.1 x.2

structure Arrow (m : Lvl) (x y : Lift) (a : GLQr) : Prop where
  snd : y.2 = GLQr.real a • x.2
  fst : ∃ k ∈ K m, y.1 = GLQr.ad a * x.1 * k

namespace Arrow

variable {x y u : Lift}

lemma proj_eq : proj m x = proj m y ↔ ∃ a, Arrow m x y a :=
  point_eq.trans (exists_congr fun _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.snd,h.fst⟩⟩)

omit [Model]

lemma mul (h : Arrow m y u b) (h' : Arrow m x y a) : Arrow m x u (b*a) := by
  obtain ⟨k,hk,e⟩ := h.fst
  obtain ⟨l,hl,e'⟩ := h'.fst
  exact ⟨by rw [map_mul,mul_smul,h.snd,h'.snd],
    _,mul_mem hl hk,by simp [e,e',mul_assoc]⟩

lemma eq (h : Arrow m x y a) (h' : Arrow m x y b) : a = b := by
  obtain ⟨k,hk,e⟩ := h.fst
  obtain ⟨l,hl,e'⟩ := h'.fst
  refine (inv_mul_eq_one.mp (neat (g:=x.1) (m:=m) (τ:=x.2) ?_ ?_))
  · rw [map_mul,map_inv,mul_smul, ← h'.snd, h.snd, inv_smul_smul]
  · simpa only [map_mul,map_inv,mul_assoc, ← mul_assoc (GLQr.ad b),
      show GLQr.ad b * x.1 = GLQr.ad a * x.1 * k * l⁻¹ by rw [←e,e']; simp,
      inv_mul_cancel_left] using mul_mem hk (inv_mem hl)

end Arrow

def realizes (S : Scalar (K m) R) (F : GLAd → ℍ → R) :=
  ∀ {x y a}, Arrow m x y a → F y.1 y.2 - F x.1 x.2 = S.val (a,x.1)

lemma exists_realizes (S : Scalar (K m) R) : ∃ F, realizes S F := by
  let r (x : Lift) := Function.invFun (proj m) (proj m x)
  choose a h using fun x => Arrow.proj_eq.mp (show proj m (r x) = proj m x from
    Function.invFun_eq ⟨x,rfl⟩)
  refine ⟨fun g z => S.val (a (g,z), (r (g,z)).1), fun {x y b} e => ?_⟩
  have q : r x = r y := congrArg (Function.invFun (proj m)) (Arrow.proj_eq.mpr ⟨_,e⟩)
  have hb : a y = b * a x := Arrow.eq (h y) (e.mul (q ▸ h x))
  obtain ⟨k,hk,ex⟩ := (h x).fst
  have hs := mem_symbols.mp S.property
  change S.val (a y, (r y).1) - S.val (a x,(r x).1) = _
  rw [← q,hb,hs.1.mul,add_sub_cancel_right,ex,hs.2.trivial hk]

structure Patch (F : GLAd → ℍ → R) (x : Surface m) (U : Set (Surface m))
    (P : Surface m → R) : Prop where
  nh : U ∈ 𝓝 x
  cusp : ∀ y ∈ U, y.support ∉ Y m → y = x
  ok (h : GLAd) (z : ℍ) : point m h z ∈ U →
    ∀ᶠ w in 𝓝 z, P (point m h w) - F h w = P (point m h z) - F h z

variable {S : Scalar (K m) R} {F : GLAd → ℍ → R}

/-- Given a local potential on one sheet, it works on all sheets. -/
lemma patch (h : realizes S F) (x : Surface m) (g : GLAd)
    {s : Set ℍ} (hs : IsOpen s)
    (hf : ∀ z ∈ s, ∀ w ∈ s, point m g z = point m g w → F g z = F g w)
    (hn : ∀ᶠ y in 𝓝 x, (∃ z ∈ s, point m g z = y) ∨ y = x ∧ y.support ∉ Y m) :
    ∃ U P, Patch F x U P := by
  have hex (y : Surface m) : ∃ r, ∀ z ∈ s, point m g z = y → r = F g z := by
    by_cases hy : ∃ z ∈ s, point m g z = y
    · obtain ⟨z,hz,rfl⟩ := hy; exact ⟨_,fun w hw e => hf z hz w hw e.symm⟩
    · exact ⟨0,fun z hz e => (hy ⟨z,hz,e⟩).elim⟩
  choose P hP using hex
  refine ⟨_,P,hn,?_,?_⟩
  · rintro y (⟨z,_,rfl⟩|⟨e,_⟩) hy
    · exact (hy (point_interior ..)).elim
    · exact e
  intro k z hz
  obtain ⟨w,hw,ew⟩ := Or.resolve_right hz (·.2 (point_interior ..))
  obtain ⟨a,rfl,e⟩ := point_eq.mp ew.symm
  have r (u : ℍ) (hu : GLQr.real a • u ∈ s) :
      P (point m k u) - F k u = S.val (a,k) := by
    have arrow : Arrow m (k,u) (g,GLQr.real a • u) a := ⟨rfl,e⟩
    rw [hP (point m k u) _ hu (Arrow.proj_eq.mpr ⟨_,arrow⟩).symm]
    exact h arrow
  exact ((continuous_const_smul (GLQr.real a)).continuousAt.eventually
    (eventually_mem_set.mpr (hs.mem_nhds hw))).mono fun u hu =>
      (r u hu).trans (r z hw).symm

open MixedTate.Elliptic MixedTate.Elliptic.MCurve in
lemma high_equal (h : realizes S F) (g : GLAd.K) {z w : ℍ}
    (hz : 1 < z.im) (hw : 1 < w.im)
    (e : point m g.val z = point m g.val w) : F g.val z = F g.val w := by
  obtain ⟨a,rfl,r⟩ := point_eq.mp e
  obtain ⟨b,rfl⟩ := Rel.toSl g g r
  symm
  refine sub_eq_zero.mp ((h (x := (g.val,z)) (y := (g.val,_)) ⟨rfl,r⟩).trans
    ((mem_symbols.mp S.property).1.upper _ _ ?_))
  rw [real_sl] at hw
  rw [GLQr.sl_entry, Int.cast_eq_zero]
  exact not_ne_iff.mp fun ne => hw.not_ge
    ((im_le_inv z b ne).trans (div_le_one_of_le₀ hz.le z.im_pos.le))

lemma patches (h : realizes S F) (x : Surface m) : ∃ U P, Patch F x U P := by
  by_cases hx : x.support ∈ Y m
  · obtain ⟨g,z,rfl⟩ := point_surj hx
    obtain ⟨l,_,hl,_⟩ := (chart m g.val z).exists_inverse
    obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp hl
    refine patch h _ g.val ho
      (fun _ hu _ hv e => congrArg _
        ((hs hu).symm.trans ((congrArg l e).trans (hs hv)))) ?_
    rw [← (chart ..).map_nhds_eq,eventually_map]
    exact (eventually_mem_set.mpr (ho.mem_nhds hz)).mono fun w hw => .inl ⟨_,hw,rfl⟩
  · obtain ⟨g,rfl⟩ := cusp_surj hx
    refine patch h _ g.val (isOpen_lt continuous_const continuous_im)
      (fun _ hu _ hw => high_equal h g hu hw) ?_
    filter_upwards [cusp_nhds m g]
    rintro _ (rfl|hh)
    · exact .inr ⟨rfl,hx⟩
    · exact .inl hh

lemma descend (h : realizes S F) :
    ∃ c, (cochain R (Surface m)).Cycle c ∧ ∀ g, pb (sheet m g) c = d (F g) := by
  choose U P hP using patches h
  obtain ⟨c,hc,hon⟩ := glue P U (fun x => ⟨_,(hP x).nh⟩) (by
    rintro i j x ⟨hi,hj⟩
    by_cases hx : x.support ∈ Y m
    · obtain ⟨g,z,rfl⟩ := point_surj hx
      rw [← (chart ..).map_nhds_eq,eventually_map]
      filter_upwards [(hP i).ok _ _ hi,(hP j).ok _ _ hj] with w ei ej
      exact sub_eq_sub_iff_sub_eq_sub.mp
        ((sub_eq_sub_iff_sub_eq_sub.mp ei).trans (sub_eq_sub_iff_sub_eq_sub.mp ej).symm)
    · obtain rfl := (hP i).cusp x hi hx
      obtain rfl := (hP j).cusp x hj hx
      simp)
  exact ⟨_,hc,fun g => eq_d (pb_cycle _ hc) fun z =>
    let v := hP (point m g z)
    (((hon _).at' v.nh).pull _).change (v.ok g z (mem_of_mem_nhds v.nh))⟩

/-! ## Identification -/

def Reads (v : cohom R (Surface m) 1) (w : Par (K m) R) : Prop :=
  ∀ g a (ha : a ∈ loop (K m) g) z (p : Path z (GLQr.real a • z)),
    w.val (a,g) = loopValue (turnPath ha p) v

lemma Gauge.reads (hc : (cochain R (Surface m)).Cycle c) (P : Gauge c) :
    Reads ((cochain R _).cl c) (Scalar.restrict P.symbol) :=
  fun _ _ ha _ p => (P.formula ha p).trans (loopValue_cl _ hc).symm

lemma surj (w : Par (K m) R) : ∃ v, Reads v w := by
  obtain ⟨S,rfl⟩ := Scalar.restrict_surjective w
  obtain ⟨F,h⟩ := exists_realizes S
  obtain ⟨c,hc,hF⟩ := descend h
  refine ⟨(cochain R _).cl c,fun g a ha z p => ?_⟩
  rw [loopValue_cl _ hc, Scalar.restrict_apply _ ha]
  change _ = pathEval p (pb (sheet m g) c)
  rw [hF,eval_d]
  refine (h (x:=(g,z)) (y:=(g,_)) ⟨rfl,?_⟩).symm
  exact ⟨_,inv_mem (mem_loop.mp ha),by simp⟩

lemma unique {v : cohom R (Surface m) 1} {w w'} (h : Reads v w) (h' : Reads v w') :
    w = w' :=
  Par.ext fun _ _ ha => (h _ _ ha I (PathConnectedSpace.somePath ..)).trans (h' ..).symm

variable [AnRegular]

lemma total (v : cohom R (Surface m) 1) : ∃ w, Reads v w := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj v
  obtain ⟨P⟩ := gauge hc
  exact ⟨_,P.reads hc⟩

def read : cohom R (Surface m) 1 →ₗ[R] Par (K m) R where
  toFun v := (total v).choose
  map_add' v v' := unique (total _).choose_spec fun _ _ ha _ p => by
    rw [map_add, ← (total v).choose_spec _ _ ha _ p, ← (total v').choose_spec _ _ ha _ p]
    rfl
  map_smul' t v := unique (total _).choose_spec fun _ _ ha _ p => by
    rw [loopValue_smul, ← (total v).choose_spec _ _ ha _ p]; rfl

lemma bijective : Function.Bijective (read (R:=R) (m:=m)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨c,hc,rfl⟩ := Cx.cl_surj v
    obtain ⟨P⟩ := gauge hc
    exact (Cx.cl_eq_zero hc).mpr (P.exact_of_zero hc
      ((unique (P.reads hc) (total _).choose_spec).trans hv))
  · intro w
    obtain ⟨v,h⟩ := surj w
    exact ⟨v,unique (total v).choose_spec h⟩

end PotentialCalculation

variable [AnRegular]

open PotentialCalculation

/-- Identification by periods on loops. -/
def periods (m : Lvl) (R : Type) [CommRing R] :
    cohom R (Surface m) 1 ≃ₗ[R] Par (K m) R :=
  LinearEquiv.ofBijective PotentialCalculation.read bijective

lemma periods_eval (v : cohom R (Surface m) 1) (ha : a ∈ loop (K m) g)
    (p : Path z (GLQr.real a • z)) :
    (periods m R v).val (a,g) = loopValue (turnPath ha p) v :=
  (total v).choose_spec _ _ ha _ p

lemma periods_coeff {S : Type} [CommRing S] (i : R →+* S)
    (v : cohom R (Surface m) 1) :
    periods m S ((post _ i.toAddMonoidHom).H 1 v) = Par.map i (periods m R v) :=
  Par.ext fun g a ha => by
    let p := PathConnectedSpace.somePath I (GLQr.real a • I)
    rw [Par.map_apply,periods_eval _ ha p,periods_eval _ ha p,loopValue_post]; rfl

lemma periods_transport (f : C(Surface n, Surface m)) (v : cohom R (Surface m) 1)
    (ha : a ∈ loop (K n) g) (hb : b ∈ loop (K m) h)
    (r : ℍ → ℍ) (hr : Continuous r)
    (ha' : ∀ z, r (GLQr.real a • z) = GLQr.real b • r z)
    (e : ∀ z, f (point n g z) = point m h (r z)) :
    (periods n R (pullH R f 1 v)).val (a,g) = (periods m R v).val (b,h) := by
  let p := PathConnectedSpace.somePath I (GLQr.real a • I)
  rw [periods_eval _ ha p, periods_eval _ hb ((p.map hr).cast rfl (ha' I).symm)]
  refine (loopValue_pull f _ v).trans (DFunLike.congr_fun (loopValue_congr ?_) v)
  intro t; rw [Path.map_coe,Function.comp_apply,turn_apply,turn_apply]; exact e _

variable [Tracks]

lemma periods_pull (hg : Dom m n g) (v : cohom R (Surface m) 1) :
    periods n R (pullH R (act hg) 1 v) = Par.pull g hg.2 (periods m R v) :=
  Par.ext fun _ _ ha => by
    rw [Par.pull_apply _ _ _ ha]
    exact periods_transport _ _ ha (loop_shift _ hg.2 ha) id continuous_id
      (fun _ => rfl) (act_point hg _)

theorem assemblyStepHol (h : ParES) : HolCurves := by
  obtain ⟨P⟩ := h
  exact ⟨{
    toHolTower := tower
    es m := (periods m ℂ).trans (P.es m)
    es_pull hg x i := by
      have e := P.es_pull hg (periods _ ℂ x) i
      erw [← periods_pull] at e
      exact e
  }⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

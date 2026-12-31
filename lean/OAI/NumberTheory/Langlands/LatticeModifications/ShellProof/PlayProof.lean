module

import OAI.NumberTheory.Langlands.LatticeModifications.Period.Gauge
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.FrameProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BandClass.Band
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cofinal

/-!
# Playback and moves
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Period Traj EN Digit Compression ArithmeticIntersections.Meters

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ} (k : Player P w)
    {M : Lab finiteKit} {z : Msg ι Unit M}
    {E F : Env p ι} {N N' : ℝ → Fr p ι} {s t : ℝ}

lemma env (Λ : Period ι) (h : StepOn N (slit p)) (t : ℝ) :
    ∃ E : Env p ι, E.Λ = Λ ∧ Holds E N t := by
  obtain ⟨_,g,b,j,_⟩ := exists_test (T := (⟨Λ,N⟩ : Traj p ι)) h t
  exact ⟨⟨Λ,g,b⟩,rfl,j⟩

lemma widen (f : E.Finer F) (h : Holds F N t) : Holds E N t :=
  h.widen f.top f.bot

lemma common (he : E.Λ = F.Λ) : ∃ G, Env.Finer G E ∧ G.Finer F := by
  obtain ⟨n,t,u⟩ := ((eventually_lat_uniform_pow E.g 1).and
    (eventually_lat_uniform_pow F.g 1)).exists
  obtain ⟨m,v,w⟩ := ((eventually_lat_uniform_pow 1 E.b).and
    (eventually_lat_uniform_pow 1 F.b)).exists
  let g := uniform p.val ι ^ n
  refine ⟨⟨E.Λ,g⁻¹,_⟩,⟨rfl,?_,v⟩,he,?_,w⟩ <;>
    apply (lat_mul_le_mul (d := g)).mp
  · change lat _ ≤ lat (g*g⁻¹)
    rwa [mul_inv_cancel]
  · change lat _ ≤ lat (g*g⁻¹)
    rwa [mul_inv_cancel]

variable [Digit.API] [∀ n : ℕ, ∀ [Fact n.Prime], Fr.API n]
include k

lemma ok (hz : z.Valid) (ht : 0 ≤ t) (h : Holds E N t) :
    OK w z E.dest t (E.point P N t) :=
  ⟨k.good,hz,mark E,caps k ht h⟩

variable [BandClass] [ShellBaseAPI] [EmPaddingTheorem]

lemma same (hz : z.Valid) (f : E.Finer F) (ht : 0 ≤ t) (h : Holds F N t) :
    E.run P z t (E.path N t) = F.run P z t (F.path N t) :=
  (ok k hz ht h).y.precision (mark E) (refines k f ht h)

lemma plays (hz : z.Valid) (ht : 0 ≤ t) (h : Holds E N t) {Λ} (e : E.Λ = Λ) :
    played P z Λ N t = compress z E.dest t (E.point P N t) := by
  subst Λ
  let goal (y : State H M) := ∀ F, F.Λ = E.Λ → Holds F N t → y = F.run P z t (F.path N t)
  refine Classical.epsilon_spec (p := goal) ⟨E.run P z t (E.path N t),?_⟩ E rfl h
  intro F eq h'
  obtain ⟨_,a,b⟩ := common eq
  exact (same k hz b ht h).symm.trans (same k hz a ht h')

theorem playProof : PlayLaws ι P w where
  toPlayer := k
  valid := mark
  caps _ := caps k
  lon _ := length k
  dist_sq _ := distance k
  refine_point f _ _ ht _ h := refines k f ht h
  played_eq E _ _ hz _ _ ht h := plays k hz ht (E := E) h rfl
  dist_played_of_subTo Λ _ _ hz _ _ h h' t ht hs := by
    obtain ⟨_,e,m⟩ := env Λ h t
    obtain ⟨_,e',n⟩ := env Λ h' t
    obtain ⟨E,f,g⟩ := common (e.trans e'.symm)
    rw [plays k hz ht (widen f m) (f.eq.trans e), plays k hz ht (widen g n) (g.eq.trans e')]
    refine (pow_le_pow_left₀ dist_nonneg
      ((ok k hz ht (widen f m)).y.digit (caps k ht (widen g n))) 2).trans ?_
    rw [k.point_dist E hs (widen f m) (widen g n) ht, ShellBaseAPI.rate E, ShellBaseAPI.rate E]
    exact le_of_eq (by ring)

open Matrix
variable {d : GL ι ℚ}

set_option backward.isDefEq.respectTransparency.types false in
omit [ShellBaseAPI] [BandClass] in
lemma warp (ht : 0 ≤ t) (h : Holds E N t) (h' : Holds F N' t)
    (hg : lat (castQ _ d * E.g) = lat F.g) (hb : lat (castQ _ d * E.b) = lat F.b)
    (wp : Warp (p := p) ⟨E.Λ,N⟩ ⟨F.Λ,N'⟩ d t) :
    Refines F.dest (E.dest.push (lin (E.Λ.trans F.Λ d)) (.refl Unit))
      t (F.point P N' t) (E.point P N t) := by
  have ha : E.Λ.Away F.Λ p d := wp.away
  let := k.good.control
  let := k.good.split
  let a := relEquiv hg hb
  let f : E.lab.Hom F.lab := ⟨a.toLinearMap.toAddMonoidHom,trivial⟩
  let g : F.lab.Hom E.lab := ⟨a.symm.toLinearMap.toAddMonoidHom,trivial⟩
  rw [← state k ht h, ← state k ht h']
  refine Transfer.const (transferP g a.symm.surjective (mark F) (ha.push hg) ?_
    (fun _ => (range k ht h').1) (fun _ => ?_) (fun _ => ?_))
  · let b := E.dest.J.moveEquiv (lin (E.Λ.trans F.Λ d)) (.refl Unit)
    intro j
    obtain ⟨x,rfl⟩ := b.surjective j
    change a.symm (F.dest.digit ⟨b x,_⟩) = E.dest.digit (b.symm (b x))
    rw [b.symm_apply_apply]
    have eq : ((ha.atP hg).mlEquiv x).val = (b x).val := by
      rw [Match.mlEquiv_val, trans_atP]
      rfl
    apply a.injective
    rw [a.apply_symm_apply]
    refine Eq.trans (congrArg F.dest.digit ?_) (ha.mark_digit hg hb x)
    exact Subtype.ext eq.symm
  · refine emit k ht h' h (castQ _ d)⁻¹ g (fun x => ⟨_,rfl, relMap_digit _
        (carries_val.mpr (lat_mul_eq_inv_mul.mp hg).le)
        (carries_val.mpr (lat_mul_eq_inv_mul.mp hb).le) x⟩) ?_
    simpa using wp.symm.sub
  · obtain ⟨A,φ,hφ⟩ := flagP f a.surjective
    have le : pt P F N' t ≤ (pt P E N t).quot φ := by
      rw [Em.le_quot, hφ]
      exact emit k ht h h' (castQ _ d) f
        (fun x => ⟨_,rfl,relMap_digit _ (carries_val.mpr hg.le) (carries_val.mpr hb.le) x⟩)
        wp.sub
    rw [← Em.lon_quot_add_ker φ (pt P E N t)]
    refine (lon_le le).trans (le_add_of_nonneg_right ?_)
    have h0 := lon_le (Em.c_le_ker φ (range k ht h).1)
    rwa [Em.state_c, lon_anchor, zero_mul] at h0

omit [BandClass] in
theorem gauge (ht : 0 ≤ t) (h : Holds E N t) (h' : Holds F N' t)
    (hg : lat (castQ _ d * E.g) ≤ lat F.g) (hb : lat F.b ≤ lat (castQ _ d * E.b))
    (wp : Warp (p := p) ⟨E.Λ,N⟩ ⟨F.Λ,N'⟩ d t) :
    Refines F.dest (E.dest.push (lin (E.Λ.trans F.Λ d)) (.refl Unit))
      t (F.point P N' t) (E.point P N t) := by
  let G : Env p ι := ⟨F.Λ,castQ _ d * E.g,castQ _ d * E.b⟩
  have j : Holds G N' t := wp.bounds h'.step h
  exact (refines k (E := F) (F := G) ⟨rfl,hg,hb⟩ ht j).trans (warp k (d := d) (F := G) ht h j rfl rfl wp)

lemma translated (hz : z.Valid) (ht : 0 ≤ t) (h : Holds E N t)
    {T : Traj p ι} (hs : StepOn T.M (slit p)) {g}
    (see : See ⟨E.Λ,N⟩ T g t) :
    played P z T.Λ T.M t =
      compress z (E.dest.push (lin g) (.refl Unit)) t (E.point P N t) := by
  obtain ⟨d,wp,rfl⟩ := see
  let F : Env p ι := ⟨T.Λ,castQ _ d * E.g,castQ _ d * E.b⟩
  have j : Holds F T.M t := wp.bounds hs h
  rw [plays k hz ht j rfl]
  have r := warp k (F := F) (d := d) ht h j rfl rfl wp
  have ok : OK w z (E.dest.push (lin (E.Λ.trans T.Λ d)) (.refl Unit)) t (E.point P N t) :=
    ⟨k.good,hz,(mark E).push ..,caps k ht h⟩
  exact ok.y.precision (mark F) r

variable (hz : z.Valid)
include hz

omit [BandClass] [ShellBaseAPI] [EmPaddingTheorem] [∀ n : ℕ, ∀ [Fact n.Prime], Fr.API n] in
lemma read_ok (ht : 0 ≤ t) {x} (h : E.geom.Window 0 t x) :
    OK w z E.dest t (E.read P x) :=
  ⟨k.good,hz,mark E,((emulates E k).caps h.valid ..).mpr ⟨ht,h⟩⟩

omit [ShellBaseAPI] [EmPaddingTheorem] [∀ n : ℕ, ∀ [Fact n.Prime], Fr.API n] in
lemma dist_run (ht : 0 ≤ t) {x y} (h : E.geom.Window 0 t x) (j : E.geom.Window 0 t y) :
    dist (E.run P z t x) (E.run P z t y) ^ 2 ≤ w * E.geom.dSq x y :=
  (pow_le_pow_left₀ dist_nonneg ((read_ok k hz ht h).y.digit (read_ok k hz ht j).caps) 2).trans
    ((emulates E k).dSq h.valid j.valid).le

theorem moves : ShellMoves P w z where
  toPlayLaws := playProof k
  valid_msg := hz
  read_lon E := (emulates E k).lon
  read_pair E := (emulates E k).dSq
  read_norm E x h := by
    rw [← (emulates E k).std]; exact (emulates E k).dSq h E.geom.valid_std
  read_ok _ _ _ ht h := read_ok k hz ht h
  dist_run _ _ _ _ ht h j := dist_run k hz ht h j
  see_eq := by
    rintro ⟨Λ,N⟩ T hs hs' t ht h
    obtain ⟨E,rfl,j⟩ := env Λ hs t
    rw [translated k hz ht j hs' h,
      show lin (1 : GL ι ℝ) = .refl _ _ from LinearEquiv.ext (lin_one),
      Mark.push_refl]
    exact plays k hz ht j rfl
  transport := by
    rintro ⟨Λ,N⟩ T hs hs' t ht g h ε pos small near
    obtain ⟨E,rfl,j⟩ := env Λ hs t
    change dist (played P z E.Λ _ _) _ ≤ _
    rw [translated k (hz.push _ _) ht j hs' h, plays k hz ht j rfl]
    exact (ok k hz ht j).y.transport _ _ pos small near
  warm := by
    intro K E T x G t s h
    obtain ⟨_,_,_,hx,_⟩ := h.fits
    have gn := (abs_nonneg _).trans h.ready.moment
    refine le_of_sq_le_sq ?_ (by positivity)
    have bw := (Fr.path_ray h.bounds.bounds).window ⟨hx.nonneg,le_rfl⟩
    rw [plays k hz hx.nonneg h.bounds.bounds h.bounds.eq, mul_pow,
      Real.sq_sqrt k.good.pos.le, mul_comm]
    exact (dist_run k hz hx.nonneg hx.window bw).trans
      (mul_le_mul_of_nonneg_left h.ready.error k.good.pos.le)

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof

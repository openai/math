module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LockIn
import OAI.NumberTheory.Langlands.RawPP.Length.LengthAlg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.GaloisReciprocity.TraceSlot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Long windows detect splitting
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Arith Filter
open scoped Topology Ac

variable {L : ℝ} {f : Fixture L} {v : Venue f} {t : Terrain} {D : Desk t}
  {k : Mat} {a b c d : ℝ}

structure Panel (v : Venue f) (D : Desk t) where
  b : Broadcast v D
  X : t.Frame L
  w : ℝ
  p : t.good


namespace Panel
variable (z : Panel v D)

abbrev A (k) := (z.b.T.array k).S z.X z.w
abbrev win := z.b.red z.X z.w z.p
abbrev glow := z.b.wave (a := k) z.X z.w z.p
abbrev tap a b : (D.wheel z.p).Hom (z.win a b).toPP :=
  z.b.showAt.localAt z.p z.X z.w a b

variable (x : D.F.pred k) (u : D.S.pred k) (i : ℤ)

abbrev color a b := z.b.showAt.ink z.p u i z.X z.w a b
def shade a b : Sb (v.B.P.reduce z.p a b (z.A k).obj) :=
  z.glow a b x ⊓ z.color u i a b
def hit a b := rk (z.shade x u i a b)

lemma hit_add (ab : a ≤ b) (bc : b ≤ c) :
    z.hit x u i a c ≤ z.hit x u i a b + z.hit x u i b c := by
  have := z.b.valid.places.spec (p := z.p) trivial
  refine le_trans (Page.wt_ses ((v.B.P.place z.p).slide_short ab bc (z.A k).obj)
    (z.shade x u i a c)).le ?_
  have forU := z.b.laws.warm.for_ink z.p u
  let cut := z.b.showAt.glyph x z.X z.w
  apply add_le_add
  · erw [shade,Mor.pull_inf]
    exact rk_mono (inf_le_inf
      ((v.B.P.spec z.p).slide_prefix_pull_sp ab bc _ cut).le
      (forU.pre i trivial ab bc).le)
  · refine rk_mono (show ((v.B.P.place z.p).slide a c b c _).push (z.shade x u i a c) ≤
      z.shade x u i b c from ?_)
    apply le_inf
    · exact le_trans (Mor.push_mono _ inf_le_left)
        ((v.B.P.spec z.p).slide_suffix_push_sp ab bc _ cut).le
    · exact le_trans (Mor.push_mono _ inf_le_right)
        (forU.suf i trivial ab bc).le

lemma hit_eq [FitKit] (ab : a ≤ b) (ed : d - c = b - a) :
    z.hit x u i a b = z.hit x u i c d := by
  have := z.b.valid.places.spec (p := z.p) trivial
  have ha : Halo (z.shade x u i a b) (z.shade x u i c d) :=
    (Halo.sp (v.B.P.spec z.p) _ _).inf
      ((z.b.laws.warm.for_ink z.p u).halo (FitKit.array v.B _ z.b.valid _) i z.X z.w ab ed)
  exact ha.weight ab ed

lemma amplify [FitKit] (ab : a ≤ b) (n : ℕ) :
    z.hit x u i 0 ((n+1) * (b-a)) ≤ (n+1) * z.hit x u i a b := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact (z.hit_eq x u i ab (sub_zero _)).ge
  | succ n ih =>
    push_cast
    have k : 0 ≤ ((n:ℝ)+1)*(b-a) := mul_nonneg (by positivity) (sub_nonneg.mpr ab)
    refine le_trans (z.hit_add x u i k (by linear_combination ab)) ?_
    exact le_trans (add_le_add ih (z.hit_eq x u i ab (by ring)).ge) (by ring_nf;exact le_rfl)

lemma glow_rank (ab : a ≤ b) : rk (z.glow a b x) = (b-a) * z.X.val.mass * rk x := by
  simpa only [width,max_eq_left (sub_nonneg.mpr ab)] using! z.b.wave_rank z.X z.w z.p a b x

lemma tap_rank (y : (D.wheel z.p).pred k) (ab : a ≤ b) :
    rk (z.tap a b y) = (b-a) * z.X.val.mass * rk y := by
  have e := z.b.laws.length z.p y z.X z.w ab
  rw [len_rk z.b.valid.places,z.b.unit,one_mul,mul_comm (rk y)] at e
  exact e

lemma split {S T : RankPP Mat} (g : S.Hom T.toPP) (x : T.pred k)
    {u v : S.pred k} (h : IsCompl u v) :
    x ⊓ g u ⊔ x ⊓ g v = x ↔ rk x ≤ rk (x ⊓ g u) + rk (x ⊓ g v) := by
  have d : Disjoint (g u) (g v) :=
    disjoint_iff.mpr (by rw [← g.app_inf, h.inf_eq_bot, g.app_bot])
  have e := Ranked.rk_sup_add_rk_inf (x ⊓ g u) (x ⊓ g v)
  rw [(d.mono inf_le_right inf_le_right).eq_bot] at e
  simp at e
  rw [←e]
  exact ⟨fun h => le_of_eq (congrArg _ h.symm),
    eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left)⟩

lemma hit_split {u v' : D.S.pred k} (h : IsCompl u v') (ab : a ≤ b)
    (ok : (b-a) * z.X.val.mass * rk x ≤ z.hit x u i a b + z.hit x v' i a b) :
    z.shade x u i a b ⊔ z.shade x v' i a b = z.glow a b x := by
  refine (split (S := D.S.toRankPP) (T := z.win a b)
    ((z.tap a b).comp (D.read z.p i).toHom) (z.glow a b x) h).mpr ?_
  rw [z.glow_rank x ab]
  exact ok

lemma silent [Excess v.B.R] {k j : Mat.Obj} (f : Mor k j) (x : D.F.pred k) (y : D.F.pred j) :
    Tendsto (fun d => z.b.noise z.X z.w z.p 0 d f x y / (d * z.X.val.mass)) atTop (𝓝 0) := by
  have hp := z.X.val.mass_pos
  have := z.b.valid.places.spec (p := z.p) trivial
  rw [Metric.tendsto_nhds]
  intro ε he
  let X : (z.A k).Cut := z.b.showAt.glyph x z.X z.w
  let Y : (z.A j).Cut := z.b.showAt.glyph y z.X z.w
  let K := ({(X,Y)} : Set _)
  let g : Mor (z.A k).obj (z.A j).obj := (z.b.T.S z.X z.w).objArrayMat f
  obtain ⟨r,b⟩ := excessMap_wide g (show IsCompact K from isCompact_singleton)
    (mul_pos hp (half_pos he))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop r] with d hd rd
  have w : width 0 d = d := by simp [width,hd.le]
  specialize b (v.B.P.spec z.p) 0 d
    (by simpa only [z.b.valid.places.weight trivial,w, one_mul] using rd) X Y rfl
  rw [w] at b
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (z.b.noise_nonneg ..) (mul_pos hd hp).le)]
  exact lt_of_le_of_lt ((div_le_iff₀' (mul_pos hd hp)).mpr (le_trans b (mul_assoc ..).symm.le))
    (half_lt_self he)

/-- Pitch extension whose overlaps are bounded by those in any one target window. -/
lemma pitch [FitKit] [Excess v.B.R] (ab : a < b) :
    ∃ q : D.Pitch z.p, ∀ (i) (x : D.F.Single) (u : D.S.Single),
      (b-a) * z.X.val.mass * rk (q.focus x ⊓ q.lift (D.read z.p i u)) ≤ z.hit x u i a b := by
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  have top : U.f ≤ atTop := Ultrafilter.of_le _
  have : U.CI := ⟨id,tendsto_id'.mpr top⟩
  let d (n : ℕ) := (n+1) * (b-a)
  have diff := sub_pos.mpr ab
  have pos (n) : 0 < d n := mul_pos (by positivity) diff
  have tall : Tendsto d U.f atTop :=
    Tendsto.atTop_mul_const diff (tendsto_atTop_mono
      (fun n => show (n:ℝ) ≤ (n:ℝ) + 1 from le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.mono_left top))
  let W (n) := z.win 0 (d n)
  let m (n) := d n * z.X.val.mass
  have mp (n) := mul_pos (pos n) z.X.val.mass_pos
  let L (n) := (m n)⁻¹ • (W n).len
  have rnk {k} (x : D.F.pred k) (n) :
      L n (z.glow 0 (d n) x) = rk x := by
    change (m n)⁻¹ * rk (z.glow ..) = _
    rw [z.glow_rank x (pos n).le,sub_zero, inv_mul_cancel_left₀ (mp n).ne']
  have encTop {k} (n) : z.glow 0 (d n) (⊤ : D.F.pred k) = ⊤ := z.b.wave_top ..
  obtain ⟨s⟩ : Nonempty (Speaker U L) := by
    refine Speaker.start _ _ D.F ?_ (fun a => ?_)
    · intro n k x y le
      exact mul_le_mul_of_nonneg_left (rk_mono le) (inv_pos.mpr (mp n)).le
    · refine tendsto_const_nhds.congr (fun n => ?_)
      exact (encTop n ▸ rnk _ n).symm
  obtain ⟨focus,fe⟩ := s.encode (D := D.F.toRankPP) (fun x n => z.glow 0 (d n) x)
    encTop (fun x => tendsto_const_nhds.congr (fun n => (rnk x n).symm)) (fun f x y => by
      refine ⟨fun n => (z.b.wave_premeet _ _ _ _ _ f x y).1, ?_⟩
      refine ((z.silent f x y).comp tall).congr (fun n => ?_)
      rcases z.b.wave_premeet z.X z.w z.p 0 (d n) f x y with ⟨_,e⟩
      rw [Function.comp_apply, ← e, div_eq_inv_mul,mul_sub]
      rfl)
  let tap (n) := z.tap 0 (d n)
  obtain ⟨lift,leq⟩ := s.encode (D := (D.wheel z.p).toRankPP) (fun x n => tap n x)
    (fun n => (tap n).app_top) (fun x => tendsto_const_nhds.congr (fun n => by
      change _ = (m n)⁻¹ * rk (z.tap _ _ x)
      rw [z.tap_rank x (pos n).le,sub_zero,inv_mul_cancel_left₀ (mp n).ne'])) (fun f x y => by
      dsimp only
      have e (n) := ((tap n).app_inf x _).trans
        (congrArg (tap n x ⊓ ·) ((tap n).app_pre f y))
      refine ⟨fun n => (e n).le,tendsto_const_nhds.congr fun n => ?_⟩
      rw [e n, sub_self])
  have sf {k} (x : D.S.pred k) : focus (D.sf x) = lift (D.read z.p 0 x) := by
    rw [fe,leq]
    exact congrArg _ (funext fun n => z.b.wave_sf _ _ _ _ _ z.p.property (pos n).le x)
  let q : D.Pitch z.p := ⟨s.room,lift,focus,sf,by
    intro i u v x h
    rw [fe,leq,leq,← s.lift.cls_inf, ← s.lift.cls_inf, ← s.lift.cls_sup]
    exact congrArg _ (funext fun n => z.b.laws.switch h trivial (pos n).le)⟩
  refine ⟨q,fun i x u => ?_⟩
  change _ * rk (focus x ⊓ lift _) ≤ _
  rw [fe,leq,← s.lift.cls_inf]
  let g n : (W n).pred Mat.one := z.shade x u i 0 (d n)
  refine le_of_tendsto ((s.lift.tendsto_len g).const_mul ((b-a) * z.X.val.mass))
    (Eventually.of_forall (fun n => ?_))
  change _ * ((m n)⁻¹ * z.hit x u i 0 (d n)) ≤ _
  have hp := z.X.val.mass_pos
  have eq : (b-a) * z.X.val.mass * (m n)⁻¹ = ((n : ℝ)+1)⁻¹ := by
    unfold m d
    field_simp
  rw [←mul_assoc, eq, inv_mul_le_iff₀ (by positivity : (0:ℝ)< n+1)]
  exact z.amplify x u i ab.le n

end Panel

public theorem Broadcast.rich [FitKit] [Excess v.B.R] (b : Broadcast v D)
    (h : b.firm) (X : t.Frame L) : D.Rich where
  pitch p :=
    let z : Panel v D := ⟨b, X, 0, p⟩
    ⟨(z.pitch zero_lt_one).choose⟩
  switch := by
    intro p i u v' x hc test
    apply h.reflect hc
    intro Y w a c _ ac
    let z : Panel v D := ⟨b, Y, w, p⟩
    apply z.hit_split x i hc ac
    rcases ac.eq_or_lt with rfl|ac
    · simp only [sub_self, zero_mul]
      exact add_nonneg (by unfold Panel.hit; exact rk_nonneg _) (by unfold Panel.hit; exact rk_nonneg _)
    obtain ⟨q,e⟩ := z.pitch ac
    have le := (Panel.split (S := D.S.toRankPP) (T := q.ambient.toRankPP)
      (q.lift.comp (D.read z.p i)).toHom (q.focus x) hc).mp (test q)
    rw [q.focus.rk_app] at le
    refine le_trans (mul_le_mul_of_nonneg_left le
      (mul_pos (sub_pos.mpr ac) z.X.val.mass_pos).le) ?_
    rw [mul_add]
    exact add_le_add (e i x u) (e i x v')

end OAI.NumberTheory.Langlands.GaloisReciprocity

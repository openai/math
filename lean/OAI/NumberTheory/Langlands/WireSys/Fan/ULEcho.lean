module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Echo
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# From ultraproduct embeddings to eventual-exact representations

Given embeddings of S into each ultraproduct along a refinement of l, seek
assignments representing them simultaneously. If l is countably complete,
it is enough to have assignments on generators for the attainment closure.
Cut identities then hold eventually and exactly (a countable set at a time).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open Filter Topology
open scoped Ac

variable {C : Ac} [Tensor C] {I : Type*}

structure Fan (S D : WireSys C) (l : Filter I) where
  target : {U : UFrame I // U.f ≤ l} → WireSys C
  Q u : UL u.val (fun _ => D) (target u)
  e u : S.Emb (target u)

namespace Fan

variable {S D : WireSys C} {X Y : C} {l : Filter I} (f : S.Fan D l)

def Has (x : S.pred X) (p : I → D.pred X) : Prop :=
  ∀ u, (f.Q u).cls p = f.e u x

variable {f} {x y : S.pred X} {p q : I → D.pred X}

lemma bot : f.Has (⊥ : S.pred X) (fun _ => ⊥) := fun _ => by simp

lemma top : f.Has (⊤ : S.pred X) (fun _ => ⊤) := fun _ => by simp

lemma Has.inf (h : f.Has x p) (k : f.Has y q) :
    f.Has (x ⊓ y) (fun i => p i ⊓ q i) := fun _ => by simp [h _, k _]

lemma Has.sup (h : f.Has x p) (k : f.Has y q) :
    f.Has (x ⊔ y) (fun i => p i ⊔ q i) := fun _ => by simp [h _, k _]

lemma Has.map (h : f.Has x p) (a : Mor X Y) :
    f.Has (S.map a x) (fun i => D.map a (p i)) := fun _ => by simp [h _]

lemma Has.pre (h : f.Has x p) (a : Mor Y X) :
    f.Has (S.pre a x) (fun i => D.pre a (p i)) := fun _ => by simp [h _]

lemma Has.cyl (h : f.Has x p) (Y : C) :
    f.Has (S.ten.cyl Y x) (fun i => D.ten.cyl Y (p i)) := fun _ => by simp [h _]

variable (f)

def domain : S.Sub where
  mem x := ∃ p, f.Has x p
  bot := ⟨_,bot⟩
  top := ⟨_,top⟩
  inf hx hy := hx.elim fun _ hp => hy.elim fun _ hq => ⟨_,hp.inf hq⟩
  sup hx hy := hx.elim fun _ hp => hy.elim fun _ hq => ⟨_,hp.sup hq⟩
  map a _ hx := hx.elim fun _ hp => ⟨_,hp.map a⟩
  pre a _ hx := hx.elim fun _ hp => ⟨_,hp.pre a⟩
  cyl Y _ _ hx := hx.elim fun _ hp => ⟨_,hp.cyl Y⟩

lemma approx (hx : f.domain.Approx x) {r : ℝ} (hr : 0 < r) :
    ∃ p : I → D.pred X, ∀ u, dist ((f.Q u).cls p) (f.e u x) < r := by
  obtain ⟨Y,y,hY,⟨q,hq⟩,hy⟩ := hx _ (half_pos hr)
  have hd u : dist ((f.target u).ten.cyl Y (f.e u x)) ((f.Q u).cls q) < r/2 * S.mass Y := by
    rw [hq u, ← Emb.app_cyl, Emb.dist_app]
    exact hy
  let P (i : I) (v : D.pred X) := dist (D.ten.cyl Y v) (q i) < r/2 * S.mass Y
  have h : ∀ᶠ i in l, ∃ v, P i v := by
    refine mem_iff_ultrafilter.mpr fun g hg => ?_
    let u : {U : UFrame I // U.f ≤ l} := ⟨⟨g⟩,hg⟩
    obtain ⟨p,hp⟩ := (f.Q u).surj (f.e u x)
    have ht := (f.Q u).tendsto_dist (fun i => D.ten.cyl Y (p i)) q
    rw [UL.cls_cyl, hp] at ht
    exact (ht.eventually (gt_mem_nhds (hd u))).mono fun i hi => ⟨_,hi⟩
  choose! p hp using (fun i (h : ∃ v, P i v) => h)

  refine ⟨p,fun u => lt_of_mul_lt_mul_right ?_ hY.le⟩
  conv_lhs => rw [(f.e u).mass_eq, ← WireSys.dist_cyl]
  refine lt_of_le_of_lt (dist_triangle_right _ _ ((f.Q u).cls q)) ?_
  have ht := (f.Q u).tendsto_dist (fun i => D.ten.cyl Y (p i)) q
  rw [UL.cls_cyl] at ht
  refine (add_lt_add_of_le_of_lt (le_of_tendsto ht ?_) (hd u)).trans_eq
    (show r / 2 * S.mass Y + _ = _ by ring)
  exact (h.filter_mono u.prop).mono fun i hi => (hp i hi).le

variable [CountableInterFilter l]

theorem attainClosed_domain [D.Complete] : f.domain.AttainClosed := by
  intro X x hx
  obtain ⟨r,ha,hr,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hp using (fun n => f.approx hx (hr n))
  have h : ∀ᶠ i in l, ∀ n m, dist (p n i) (p m i) ≤ r n + r m := by
    refine eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun m =>
      mem_iff_ultrafilter.mpr fun g hg => ?_
    let u : {U : UFrame I // U.f ≤ l} := ⟨⟨g⟩,hg⟩
    have hb : dist ((f.Q u).cls (p n)) ((f.Q u).cls (p m)) < r n + r m :=
      (dist_triangle_right _ _ _).trans_lt (add_lt_add (hp n u) (hp m u))
    exact ((f.Q u).tendsto_dist _ _).eventually (ge_mem_nhds hb)

  have hex : ∀ᶠ i in l, ∃ v, ∀ n, dist v (p n i) ≤ r n := by
    filter_upwards [h] with i hi
    have ht' : Tendsto (fun n => r n + r n) atTop (𝓝 0) := by simpa using ht.add ht
    have hc : CauchySeq (fun n => p n i) :=
      cauchySeq_of_le_tendsto_0 _ (fun n m _ hn hm => (hi n m).trans (add_le_add
        (ha.antitone hn) (ha.antitone hm))) ht'
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨v, fun n => (le_of_tendsto_of_tendsto' (hv.dist tendsto_const_nhds)
      (ht.add_const _) (fun m => hi m n)).trans_eq (zero_add _)⟩

  choose! q hq using (fun i (t : ∃ v, ∀ n, dist v (p n i) ≤ r n) => t)
  refine ⟨q, fun u => dist_le_zero.mp (le_trans ?_ (zero_add (0 : ℝ)).le)⟩
  refine ge_of_tendsto' (ht.add ht) fun n => ?_
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (hp n u).le)
  exact le_of_tendsto ((f.Q u).tendsto_dist ..)
    ((hex.filter_mono u.prop).mono fun i hi => hq i hi n)

variable {f}

lemma eventual_exact {g : I → ℝ} {r : ℝ} (h : Tendsto g l (𝓝 r)) :
    ∀ᶠ i in l, g i = r := by
  obtain ⟨s,_,hs,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  filter_upwards [eventually_countable_forall.mpr
    (fun n => h.eventually (Metric.ball_mem_nhds r (hs n)))] with i hi
  exact dist_le_zero.mp (ge_of_tendsto' ht fun n => (hi n).le)

lemma Has.unique (hp : f.Has x p) (hq : f.Has x q) :
    ∀ᶠ i in l, p i = q i := by
  suffices ∀ᶠ i in l, dist (p i) (q i) = 0 from this.mono fun _ => dist_eq_zero.mp
  apply eventual_exact
  refine (tendsto_iff_ultrafilter ..).mpr fun g hg =>
    (f.Q ⟨⟨g⟩,hg⟩).eq_iff.mp ((hp _).trans (hq _).symm)

lemma Has.rank (hp : f.Has x p) : ∀ᶠ i in l, rk (p i) = rk x := by
  apply eventual_exact
  refine (tendsto_iff_ultrafilter ..).mpr fun g hg => ?_
  have ht := (f.Q ⟨⟨g⟩,hg⟩).tendsto_rk p
  rwa [hp _, Emb.rk_app] at ht

lemma exists_echo (h : f.domain = ⊤) :
    ∃ e : S.Echo D l, ∀ {X} (x : S.pred X), f.Has x (e.rep x) := by
  have : ∀ {X} (x : S.pred X), ∃ p, f.Has x p := fun x =>
    (show f.domain.mem x by rw [h]; trivial)
  choose p hp using @this
  exact ⟨{
    cut X := {
      rep := @p X
      bot := (hp _).unique bot
      top := (hp _).unique top
      inf x y := (hp _).unique ((hp x).inf (hp y))
      sup x y := (hp _).unique ((hp x).sup (hp y))
      rank x := (hp x).rank
    }
    map a x := (hp _).unique ((hp x).map a)
    pre a x := (hp _).unique ((hp x).pre a)
    cyl Y _ x := (hp _).unique ((hp x).cyl Y)
  }, fun x => hp x⟩

end Fan
end OAI.NumberTheory.Langlands.WireSys

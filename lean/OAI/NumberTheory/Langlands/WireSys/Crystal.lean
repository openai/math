module

public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Specialization junctions

Often we have specializations at every angle; these needn't themselves be embeddings
(they might collapse axes!). To give a junction we only need pointwise non-collapse
of each distance in the angular limit.

See also `Junction`, `ULSpec`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open Filter
open scoped Ac Topology

universe u
variable {C : Ac.{u}} [Tensor C] {S T : WireSys C} {X Y : C}

namespace Spec

variable (f : S.Spec T)

/-- No collapse. -/
def Clear : Prop :=
  ∀ {X} (p q : S.pred X), dist (f.sp p) (f.sp q) = dist p q

variable {f} (h : f.Clear)


include h in
private lemma both (p q : S.pred X) :
    f.sp (p ⊔ q) = f.sp p ⊔ f.sp q ∧ f.sp (p ⊓ q) = f.sp p ⊓ f.sp q := by
  have a := Ranked.rk_sup_add_rk_inf (f.sp p) (f.sp q)
  rw [f.rk_sp, f.rk_sp, ← Ranked.rk_sup_add_rk_inf p q] at a
  have b := h p q
  simp only [RankMetric.dist_eq_rdist,rdist_eq] at b
  constructor
  · symm
    apply eq_of_le_of_rk_ge (f.le_sp_sup ..)
    rw [f.rk_sp]
    linarith
  · apply eq_of_le_of_rk_ge (f.sp_inf_le ..)
    rw [f.rk_sp]
    linarith

include h in
private lemma fwd (a : Mor X Y) (r : Mor Y X) (eq : r ≫ₐ a = aid Y) (p : S.pred X) :
    f.sp (S.map a p) = T.map a (f.sp p) := by
  have : T.pre a (f.sp (S.map a p)) = T.pre a (T.map a (f.sp p)) := by
    rw [← f.sp_pre_of_split a r eq, S.pre_map, T.pre_map,
      (both h _ _).1, f.sp_pre_of_split a r eq, f.sp_bot]
  replace this := congrArg (T.pre r) this
  rwa [← T.pre_seq, ← T.pre_seq, eq, T.pre_aid, T.pre_aid] at this

include h in
private lemma rev (a : Mor X Y) (r : Mor Y X) (eq : a ≫ₐ r = aid X) (p : S.pred Y) :
    f.sp (S.pre a p) = T.pre a (f.sp p) := by
  have : T.map a (f.sp (S.pre a p)) = T.map a (T.pre a (f.sp p)) := by
    rw [← f.sp_map_of_split a r eq, S.map_pre, T.map_pre,
      (both h _ _).2, f.sp_map_of_split a r eq, f.sp_top]
  replace this := congrArg (T.map r) this
  rwa [← T.map_seq, ← T.map_seq, eq, T.map_aid, T.map_aid] at this


/-- A clear specialization is an exact embedding. -/
def Clear.emb (h : f.Clear) : S.Emb T where
  app := f.sp
  app_top := f.sp_top
  app_bot := f.sp_bot
  app_sup p q := by exact (both h p q).1
  app_inf p q := by exact (both h p q).2
  app_map a p := by
    rw [← bip.lift_snd (aid _) a, S.map_seq, T.map_seq, fwd h _ _ (bip.inr_snd ..),
      f.sp_map_of_split _ _ (bip.lift_fst ..)]
  app_pre a q := by
    rw [← bip.lift_snd (aid _) a, S.pre_seq, T.pre_seq, rev h _ _ (bip.lift_fst ..),
      f.sp_pre_of_split _ _ (bip.inr_snd ..)]
  app_cyl _ _ _ := f.sp_cyl ..
  rk_app := f.rk_sp

end Spec

variable {I J : Type} {P : I → WireSys C}
  (U : UFrame I) (f : ∀ i, S.Spec (P i))

/-- A family becomes clear in ultralimit. -/
def Crystal : Prop :=
  ∀ {X} (p q : S.pred X), Tendsto (fun i => dist ((f i).sp p) ((f i).sp q)) U.f
    (𝓝 (dist p q))

def facet : S.Junction P :=
  ⟨fun p x => Tendsto (fun i => dist ((f i).sp p) (x i)) U.f (𝓝 0)⟩

theorem facet_own (p : S.pred X) : (facet U f).rel p (fun i => (f i).sp p) :=
  by simp [facet]


include f in
theorem bdd_of_spec : Bdd U P := by
  intro X
  refine ⟨S.mass X, Eventually.of_forall fun i => ?_⟩
  have e := (f i).rk_sp (X := X) ⊤
  rw [(f i).sp_top] at e
  exact le_of_eq e

variable {U f}

theorem Crystal.valid [RankQuotients.{u}] (h : Crystal U f) :
    (facet U f).Valid U := by
  obtain ⟨Q, ⟨r⟩⟩ := (bdd_of_spec U f).exists_ul
  have clear : (r.liftSpec f).Clear :=
    fun p q => tendsto_nhds_unique (r.tendsto_dist _ _) (h p q)
  have : facet U f = Junction.into r clear.emb := by
    apply Junction.ext
    exact fun p x => r.eq_iff.symm.trans eq_comm
  rw [this]
  exact Junction.valid_into ..

theorem crystal_emb (U : UFrame I) (g : ∀ i, S.Emb (P i)) :
    Crystal U (fun i => (g i).spec) := by
  intro X p q
  simp [Emb.dist_app]

theorem Crystal.pre (h : Crystal U f) (g : T.Emb S) :
    Crystal U (fun i => (f i).comp g.spec) := by
  intro X p q
  simpa [Emb.dist_app] using h (g p) (g q)


theorem facet_trans {p : S.pred X} {x y}
    (hx : (facet U f).rel p x)
    (hy : Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 0)) :
    (facet U f).rel p y := by
  change Tendsto _ _ _ at hx
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (x i) _) ?_
  simpa using hx.add hy

variable {V : UFrame J} {Q : J → WireSys C}

/-- Through a branch, crossing the facet of the composite can be checked stepwise.
No need for crystallinity. -/
theorem facet_branch (b : U.Branch V) {g : ∀ i j, (P i).Spec (Q j)}
    {p : S.pred X} {x y}
    (hx : (facet U f).rel p x) (hy : ∀ᶠ i in U.f, (facet (b.over i) (g i)).rel (x i) y) :
    (facet V (fun j => (g (b.base j) j).comp (f _))).rel p y := by
  apply facet_trans (x := fun j => (g (b.base j) j).sp (x _))
  · change Tendsto _ _ _ at hx
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => (g _ j).dist_sp_le _ _) (hx.comp b.tendsto)
  · intro N hN
    apply b.eventually_iff.mpr
    filter_upwards [hy] with i hi
    change Tendsto _ _ _ at hi
    filter_upwards [b.back i, hi hN] with j e he
    subst i
    exact he


theorem Crystal.branch (b : U.Branch V) {g : ∀ i j, (P i).Spec (Q j)}
    (hf : Crystal U f) (hg : ∀ᶠ i in U.f, Crystal (b.over i) (g i)) :
    Crystal V (fun j => (g (b.base j) j).comp (f _)) := by
  intro X p q N hN
  obtain ⟨A,ha,hop,hm⟩ := mem_nhds_iff.mp hN
  apply b.eventually_iff.mpr
  filter_upwards [hf p q (hop.mem_nhds hm), hg] with i hw hi
  filter_upwards [b.back i,
    hi ((f i).sp p) ((f i).sp q) (hop.mem_nhds hw)] with j e he
  subst i
  exact ha he

theorem Crystal.reindex {r : J → I} (hf : Crystal U f) (hr : Tendsto r V.f U.f) :
    Crystal V (fun j => f (r j)) := fun p q => (hf p q).comp hr

theorem facet_reindex {p : S.pred X} {x} {r : J → I} (hx : (facet U f).rel p x)
    (hr : Tendsto r V.f U.f) :
    (facet V (fun j => f (r j))).rel p (fun j => x (r j)) :=
  Tendsto.comp hx hr

end OAI.NumberTheory.Langlands.WireSys

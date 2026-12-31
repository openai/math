module

public import OAI.NumberTheory.Langlands.WireSys.Quoted
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Image
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Lifting winners: alignment principle

Part of the P2 continuation. Show that a map from the root extension
into the ambient system transports optimizers, as compared with another
embedding at shifted time, by using near-optimizers along sequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.Quoted

open Filter Topology
open scoped Ac

variable {C : Ac} [Tensor C] {S E : WireSys C} {X Y : C}
variable (P : S.Quoted) (f g : E.Emb S) (a : ℝ)

/-- Winners at a given target are in the common system and align across
two embeddings with a time shift. -/
def Sync (x : E.pred X) : Prop :=
  ∀ t, ∀ r ∈ Set.Ioc 0 1, ∃ y, f y = P.win t (f x) r ∧ g y = P.win (t + a) (g x) r

/-- Aligned near-winners along a sequence of targets.
We fix ℕ for use with tags at increasingly negative times. -/
def Aligns (x : ℕ → E.pred X) : Prop :=
  ∀ t, ∀ r ∈ Set.Ioc 0 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ y,
    (P.fees t).fee.Near r (f (x i)) (f y) ε ∧
    (P.fees (t+a)).fee.Near r (g (x i)) (g y) ε

variable {P f g a}

lemma Sync.fee_eq {x : E.pred X} (h : P.Sync f g a x) (t : ℝ) :
    (P.fees t).fee (f x) = (P.fees (t + a)).fee (g x) := by
  apply P.eq_of_rk P (by rw [f.rk_app, g.rk_app])
  intro r hr
  obtain ⟨_, hf, hg⟩ := h (t + Real.log 2) r hr
  rw [add_right_comm t a, ← hf, ← hg, f.rk_app, g.rk_app]

lemma aligns_of_sync {x : ℕ → E.pred X} (h : ∀ i, P.Sync f g a (x i)) :
    P.Aligns f g a x := by
  intro t r hr ε hε
  refine .of_forall fun i ↦ ?_
  obtain ⟨y, hf, hg⟩ := h i t r hr
  exact ⟨y, hf ▸ ((P.strategy ..).near r hr).mono hε.le,
    hg ▸ ((P.strategy ..).near r hr).mono hε.le⟩

lemma aligns_of_approx {x : ℕ → E.pred X}
    (h : ∀ δ : ℝ, 0 < δ → ∃ y, P.Aligns f g a y ∧ ∀ᶠ i in atTop, dist (x i) (y i) ≤ δ) :
    P.Aligns f g a x := by
  intro t r hr ε hε
  obtain ⟨y, hy, ha⟩ := h (ε/4) (by linarith)
  filter_upwards [hy t r hr (ε/2) (half_pos hε), ha] with i hi hd
  obtain ⟨u, hf, hg⟩ := hi
  refine ⟨u, (hf.perturb hr _).mono ?_, (hg.perturb hr _).mono ?_⟩ <;>
    rw [← dist_eq_rdist, Emb.dist_app, dist_comm] <;> linarith

private lemma glue_image (D : S.Fees) {x y u v b c : E.pred X}
    {r ε : ℝ} (hr : r ∈ Set.Ioc 0 1)
    (hu : D.fee.Near r (f x) (f u) (ε/10)) (hv : D.fee.Near r (f y) (f v) (ε/10))
    (hb : D.fee (f b) ≤ ε/10) (hc : D.fee (f c) ≤ ε/10) (hd : Disjoint b c)
    (hx : x ⊓ b ⊔ x ⊓ c = x) (hy : y ⊓ b ⊔ y ⊓ c = y) :
    D.fee.Near r (f (x ⊓ b ⊔ y ⊓ c)) (f (u ⊓ b ⊔ v ⊓ c)) ε := by
  simp only [f.app_sup, f.app_inf]
  have hdf : Disjoint (f b) (f c) := by
    rw [disjoint_iff, ← f.app_inf, hd.eq_bot, f.app_bot]
  refine (hu.glue hv hr hdf ?_ ?_).mono (by linarith [hu.nonneg])
  · rw [← f.app_inf, ← f.app_inf, ← f.app_sup, hx]
  · rw [← f.app_inf, ← f.app_inf, ← f.app_sup, hy]

lemma Aligns.glue {x y b c : ℕ → E.pred X}
    (hu : P.Aligns f g a x) (hv : P.Aligns f g a y)
    (hb : P.Free atTop (fun i ↦ f (b i)) ∧ P.Free atTop (fun i ↦ g (b i)))
    (hc : P.Free atTop (fun i ↦ f (c i)) ∧ P.Free atTop (fun i ↦ g (c i)))
    (hd : ∀ i, Disjoint (b i) (c i))
    (hx : ∀ i, x i ⊓ b i ⊔ x i ⊓ c i = x i)
    (hy : ∀ i, y i ⊓ b i ⊔ y i ⊓ c i = y i) :
    P.Aligns f g a (fun i ↦ x i ⊓ b i ⊔ y i ⊓ c i) := by
  intro t r hr ε hε
  have he : 0 < ε / 10 := by linarith
  filter_upwards [hu t r hr _ he, hv t r hr _ he,
    (hb.1.tendsto t).eventually_le_const he, (hc.1.tendsto t).eventually_le_const he,
    (hb.2.tendsto (t+a)).eventually_le_const he, (hc.2.tendsto (t+a)).eventually_le_const he]
    with i hi hj fb fc gb gc
  obtain ⟨_, u₁, u₂⟩ := hi
  obtain ⟨_, v₁, v₂⟩ := hj
  exact ⟨_, glue_image _ hr u₁ v₁ fb fc (hd i) (hx i) (hy i),
    glue_image _ hr u₂ v₂ gb gc (hd i) (hx i) (hy i)⟩

lemma sync_of_aligns [E.Complete] {x : E.pred X} (h : P.Aligns f g a (fun _ ↦ x)) :
    P.Sync f g a x := by
  intro t r hr
  let F (x : E.pred X) := (f x, g x)
  have hF : Isometry F := Isometry.of_dist_eq fun x y ↦ by
    rw [Prod.dist_eq, f.dist_app, g.dist_app, max_self]
  have hc : (P.win t (f x) r, P.win (t+a) (g x) r) ∈ closure (Set.range F) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨s, hs, ⟨δ, hδ, hd⟩, ⟨δ', hδ', hd'⟩⟩ :=
      ((show ∀ᶠ s in 𝓝[<] r, s ∈ Set.Ioo 0 r from Ioo_mem_nhdsLT hr.1).and
        (((P.strategy t (f x)).stable hr hε).and
          ((P.strategy (t+a) (g x)).stable hr hε))).exists
    obtain ⟨_, y, hf, hg⟩ := (h t s ⟨hs.1, hs.2.le.trans hr.2⟩ _ (lt_min hδ hδ')).exists
    refine ⟨F y, Set.mem_range_self _, ?_⟩
    rw [dist_comm, Prod.dist_eq, dist_eq_rdist, dist_eq_rdist]
    exact max_lt (hd _ (hf.mono (min_le_left ..))) (hd' _ (hg.mono (min_le_right ..)))
  rw [hF.isClosedEmbedding.isClosed_range.closure_eq] at hc
  obtain ⟨y, hy⟩ := hc
  exact ⟨y, Prod.mk.inj hy⟩


private lemma lcyl_inj (hY : 0 < S.mass Y) {x y : S.pred X}
    (h : S.ten.lcyl Y x = S.ten.lcyl Y y) : x = y := by
  have hc : S.ten.cyl Y x = S.ten.cyl Y y :=
    (S.iso (tBraid X Y)).injective h
  have h0 : rdist x y * S.mass Y = 0 := by
    rw [rdist_eq, sub_mul, ← S.rk_cyl, ← S.rk_cyl,
      S.ten.cyl_sup, S.ten.cyl_inf, hc, sup_idem, inf_idem, sub_self]
  exact rdist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hY.ne')

lemma sync_of_lcyl {x : E.pred X} (hf : f.range.AttainClosed) (hY : 0 < S.mass Y)
    (h : P.Sync f g a (E.ten.lcyl Y x)) : P.Sync f g a x := by
  intro t r hr
  obtain ⟨y, h₁, h₂⟩ := h t r hr
  rw [f.app_lcyl, P.win_lcyl _ _ _ hr] at h₁
  rw [g.app_lcyl, P.win_lcyl _ _ _ hr] at h₂
  have hy : f.range.mem (S.ten.cyl Y (P.win t (f x) r)) := by
    have hm := f.range.map (tBraid X Y).inv (f.app_mem_range y)
    rw [h₁, TensorPP.lcyl, ← PP.map_seq] at hm
    simpa using hm
  obtain ⟨u, hu⟩ := hf (Sub.approx_of_cyl hY hy)
  have hy' : y = E.ten.lcyl Y u := f.injective (by rw [h₁, f.app_lcyl, hu])
  rw [hy', g.app_lcyl] at h₂
  exact ⟨u, hu, lcyl_inj hY h₂⟩

end OAI.NumberTheory.Langlands.WireSys.Quoted

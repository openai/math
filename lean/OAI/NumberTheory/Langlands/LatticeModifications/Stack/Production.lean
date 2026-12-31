module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Wide
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Fusion
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Absorb
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Localization

/-!
# Recovery for inflated plays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter _root_.Topology PressureStat

private lemma transfer {I A B E : Type*} {U : UFrame I}
    {L : A → I → E → ℝ} {L' : B → I → E → ℝ}
    {z z' : I → ℝ → E → ℝ} {w} {r r'}
    (g : Guarantee U L z w r) (hw : 0 < w)
    (sub : ∀ b, ∃ a, L a = L' b)
    (le : ∀ i W, 0 < W → z i W ≤ z' i W)
    (box : ∀ᶠ i in U.f, ∀ W > w, Boxed (z' i W))
    (reg : ∀ m, Regular U L' m)
    (mono : ∀ P P', P' ≤ P → r' P' ≤ r P) :
    Guarantee U L' z' w r' where
  boxed := box
  pressure := reg
  recovery m := by
    have h : pressure U L' m ≤ pressure U L m := by
      by_contra! no
      obtain ⟨b,c,lt,hc⟩ := (reg m).sharp _ no
      obtain ⟨a,ha⟩ := sub b
      obtain ⟨d,hd,td⟩ := (g.pressure m).reached a
      rw [← ha] at hc
      exact (hd.trans_lt lt).ne (tendsto_nhds_unique td hc)
    filter_upwards [g.recovery m, g.boxed, box] with i ok hb hb' W pos
    have nn := sub_nonneg.mpr ((div_lt_one (hw.trans pos)).mpr pos).le
    refine (mul_le_mul_of_nonneg_left (max_le_max (mono _ _ h) le_rfl) nn).trans
      ((ok W pos).trans ?_)
    exact sub_nonpos.mp ((m i).sub_le (hb W pos) (hb' W pos)
      (fun x => sub_nonpos.mpr (le _ _ (hw.trans pos) x)))

open Anchor Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}
variable {a : S.QuakeShape} {C : Set S.clock.Color} {r : ℝ} {D : Daylight S}
variable {n : Bower l a} {m : Mode n} {Ω : Plaque S}
variable {μ : E → f.Single}
variable {b : Banner l a} {e : Episode I l a}
variable {t j c J η w : ℝ}

private lemma furnish (law : Law μ l D) (h : b.Law C r) (sup : n.Supports b)
    (hc : 0 < c) (hj : c < j) (lt : j < b.j) (ht : 0 < t)
    (he : e.Valid b C) (mi : Mild e) (th : e.Thru b C r D)
    {H} (tim : b.Timed m H e.U e.r.v) :
    ∃ L : Duet b e.r e.X e.Y μ, Displays (e := e) he.partition L Ω t ∧
      ∀ s, Regular e.U (fees b e e.r μ Ω t j) s := by
  let m₀ : Mode n := ⟨m.d, m.pos, none, by simp⟩
  obtain ⟨w, _, k, _, _, hk⟩ := law h sup m₀ Ω ∅ (by simp) e.total e.sigma hc hj lt ht zero_lt_one
  have ok : b.Timed m₀ k.H e.U e.r.v := tim.mono fun _ hi => ⟨hi.1, by simp [m₀]⟩
  obtain ⟨L,r⟩ := hk e he mi th le_rfl le_rfl ok
  exact ⟨L, r.toDisplays, (r.recovery r.actual).pressure⟩

lemma production {k : Card b m Ω} {v : Speeds S} {u δ η' : ℝ}
    {V : Set (Speeds S)} {H : Set (Hue S)}
    {L : Duet b e.r e.X e.Y μ}
    (law : Law μ l D) (h : (atSpeed b v J).Law C r) (sup : n.Supports (atSpeed b v J))
    (hc : 0 < c) (hj : c < j) (lt : j < J) (ht : 0 < t)
    (he : e.Valid (atSpeed b v J) C) (mi : Mild e) (th : e.Thru (atSpeed b v J) C r D)
    (tim : (atSpeed b v J).Timed m k.H e.U e.r.v)
    (run : Run (e := e) k he.partition L t j c η w) (hw : 0 < w)
    (lo : b.w ≤ v) (hi : v ≤ u • b.w) (hu : 1 ≤ u) (eq : u * b.j = J)
    (bound : ∀ v' ∈ V, ∀ h ∈ H, ∀ P P', P' ≤ P →
      estimate Ω h.2 t j c η' v' h.1 (P' + δ) ≤ rhs b e Ω t j c η P) :
    ∃ X : Duet (atSpeed b v J) e.r e.X e.Y μ,
      Report e k v J u he.partition X t j c η' w δ V H := by
  obtain ⟨Y,disp,reg⟩ := furnish (Ω := Ω) law h sup hc hj lt ht he mi th tim
  have good := run.toDisplays.fusion disp hu eq hi
  have up := zero_lt_one.trans_le hu
  refine ⟨_,good,run.actual,inflate_good up eq,?_⟩
  intro ι _ s play v' hv p hp
  refine transfer (run.recovery play) hw ?_ ?_ ?_ reg (bound _ hv _ hp)
  · rintro ⟨a,ha⟩
    exact ⟨⟨a,Notebook.arrays_mono (ticket_mono ht.le lo) ha⟩,rfl⟩
  · intro i W hw x
    exact fuse_bill up L Y he.partition good.laced _ i x hw
  · obtain ⟨d,box⟩ := (fuse u L Y).bill_bound (inflate v J u ∘ k.plaint s) he.partition
      good.left.ordinary.size good.right.ordinary.size
    exact box.mono fun _ ok W pos => ⟨_,_,ok W (hw.trans pos)⟩

/-- The fixed-direction law implies its local-uniform version.
Use the law at a slightly slower direction bracketing a neighborhood;
inflate rectangle prices to literally capture its bill through fusion
of representatives, while pressure for it can only be larger. -/
theorem Law.wide (law : Law μ l D) : Wide μ l D := by
  intro a b C r pos freq n sup m Ω G hG M h j c t η hc hj lt ht hη
  obtain ⟨B,hB,H,hH,δ,hδ,bound⟩ := estimate_local Ω j (mul_pos hc ht) hη b.w pos h
  obtain ⟨u,hu,v₀,hv₀,j₀,hj₀,eq,br,r₀,lo,ap⟩ := sandwich pos freq (hc.trans hj) lt hB
  let Q := h.2 + 1
  let H' := H ∩ {x | x.2 < Q}
  have hH' : H' ∈ 𝓝 h :=
    inter_mem hH (continuous_snd.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨w,hw,k,sg,sk,hk⟩ := law lo ⟨sup.root,sup.spun⟩ m Ω G hG M Q hc hj hj₀ ht (half_pos hη)
  let V := B ∩ {v | v₀ ≤ v ∧ v ≤ (u : ℝ) • v₀}
  refine ⟨V,inter_mem hB br,H',hH',w,hw,δ,hδ,u,zero_lt_one.trans_le hu,v₀,j₀,k,sg,sk,?_⟩
  intro v hv good I e he mi th total pol tim
  have valid : e.Valid (atSpeed b v₀ j₀) C :=
    ⟨he.ci,he.valid,he.season,he.partition,he.color,he.same⟩
  obtain ⟨L,run⟩ := hk e valid mi ⟨ap D _ _ th.left,ap D _ _ th.right⟩ total (le_of_lt pol.2) tim
  refine production (b := atSpeed b v₀ j₀) (J := b.j) (v := v) (k := k)
    (V := V) (H := H') (η' := η) (δ := δ) law good ⟨sup.root,sup.spun⟩ hc hj lt ht he mi th tim run
    ((mul_pos hc ht).trans hw) hv.2.1 hv.2.2 hu eq ?_
  intro v' hv' h' hh' P P' le
  rw [rhs_estimate]
  exact bound _ hv₀ _ pol.1 _ hv'.1 _ hh'.1 _ _ le

end OAI.NumberTheory.Langlands.LatticeModifications.Stack

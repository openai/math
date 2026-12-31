module

public import OAI.NumberTheory.Langlands.Digit.Direct
public import OAI.NumberTheory.Langlands.Digit.Moves
import OAI.NumberTheory.Langlands.Study.StudyWittRect

/-! # Basic properties of digit motion families -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

open Set Filter BLine Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D : Type} [AddCommGroup D]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
local notation "I" => Ioc (-logP p) 0

variable {W : Set (BLine (Tilt p (Cp p)))}
variable {U : Tilt p (Cp p) → DShell p D}
variable {s : Scale} {L : ℕ → Type} [∀ i, AddCommGroup (L i)]
  {F : Tilt p (Cp p) → OShell p L}

theorem IsoOn.mono {e : ℝ → K → DA p D ≃ₗ[A] DA p D} (he : IsoOn S V e) (h : W ⊆ V) :
    IsoOn S W e := ⟨he.step, fun u hu x => (he.reg u hu x).mono h⟩

theorem IsoOn.step_at {e : ℝ → K → DA p D ≃ₗ[A] DA p D} (he : IsoOn S V e) (z : K) :
    StepOn (fun u => e u z) I := he.step.map fun f => f z

variable {a b : ℝ}

theorem ShowsOn.mono (hU : ShowsOn S V U a b) (h : W ⊆ V) :
    ShowsOn S W U a b := by
  cases hU with
  | fst X e hX hb he eq => exact .fst X e hX hb (he.mono h) fun z hz => eq z (h hz)
  | snd X e hX hb he eq => exact .snd X e hX hb (he.mono h) fun z hz => eq z (h hz)

theorem ShowsOn.presented (hU : ShowsOn S V U a b) : PresentedOn S V U := ⟨_,_,hU⟩

theorem ShowsOn.weaken (hU : ShowsOn S V U a b) {c d} (hc : c ≤ a) (hd : b ≤ d) :
    ShowsOn S V U c d := by
  cases hU with
  | fst X e hX hb he eq => exact .fst X e hX (hb.mono hc hd) he eq
  | snd X e hX hb he eq => exact .snd X e hX (hb.mono hc hd) he eq

theorem PresentedOn.fst {E : Type} [AddCommGroup E] [Finite E] [PPower p E]
    (X : DShell p (D × E))
    (e : ℝ → K → DA p (D × E) ≃ₗ[A] DA p (D × E))
    (hX : IsShell X) (he : IsoOn S V e)
    (eqn : ∀ z, pt z ∈ V → EqOn (U z) (left (twist (fun u => e u z) X)) I) :
    PresentedOn S V U := by
  obtain ⟨_,_,hb⟩ := hX.bounded
  exact (ShowsOn.fst X e hX hb he eqn).presented

theorem PresentedOn.snd {E : Type} [AddCommGroup E] [Finite E] [PPower p E]
    (X : DShell p (E × D))
    (e : ℝ → K → DA p (E × D) ≃ₗ[A] DA p (E × D))
    (hX : IsShell X) (he : IsoOn S V e)
    (eqn : ∀ z, pt z ∈ V → EqOn (U z) (right (twist (fun u => e u z) X)) I) :
    PresentedOn S V U := by
  obtain ⟨_,_,hb⟩ := hX.bounded
  exact (ShowsOn.snd X e hX hb he eqn).presented

theorem PresentedOn.mono (hU : PresentedOn S V U) (h : W ⊆ V) : PresentedOn S W U := by
  obtain ⟨_,_,hU⟩ := hU
  exact (hU.mono h).presented

theorem OMovesOn.moves (hF : OMovesOn s S V F) : ∀ᶠ i in s.l, MovesOn S V (fun z => F z i) := by
  obtain ⟨_,_,h⟩ := hF.shows
  exact h.mp (hF.harm.mono fun _ hi hU => ⟨hU.presented,hi⟩)

theorem MovesOn.mono (hU : MovesOn S V U) (h : W ⊆ V) : MovesOn S W U :=
  ⟨hU.presented.mono h, fun x hx => hU.harm x (h hx)⟩

theorem OMovesOn.mono (hF : OMovesOn s S V F) (h : W ⊆ V) : OMovesOn s S W F := by
  obtain ⟨a,b,hb⟩ := hF.shows
  exact ⟨⟨a,b,hb.mono fun i hi => hi.mono h⟩, hF.harm.mono fun _ hi x hx => hi x (h hx),
    fun z hz => hF.equicont z (h hz)⟩

variable [Finite D] [PPower p D]

theorem ShowsOn.betweenOn (hU : ShowsOn S V U a b) {z} (hz : pt z ∈ V) :
    BetweenOn a b (U z) (-logP p) 0 := by
  cases hU with
  | fst X e hX hb he eq => exact (hb.twist (fun u => e u z)).left.congr (eq z hz).symm
  | snd X e hX hb he eq => exact (hb.twist (fun u => e u z)).right.congr (eq z hz).symm

theorem OMovesOn.bounded [∀ i, Finite (L i)] [∀ i, PPower p (L i)] (hF : OMovesOn s S V F) :
    ∃ h k : ℝ, ∀ᶠ i in s.l, ∀ z, pt z ∈ V →
      BetweenOn (s.n i * h) (s.n i * k) (F z i) (-logP p) 0 := by
  obtain ⟨a,b,h⟩ := hF.shows
  exact ⟨a,b,h.mono fun _ hi _ hz => hi.betweenOn hz⟩

theorem PresentedOn.bounded (hU : PresentedOn S V U) :
    ∃ h k, ∀ z, pt z ∈ V → BetweenOn h k (U z) (-logP p) 0 := by
  obtain ⟨a,b,h⟩ := hU
  exact ⟨a,b,fun _ hz => h.betweenOn hz⟩

theorem PresentedOn.isShell [ShellAPI] (hU : PresentedOn S V U) {z} (hz : pt z ∈ V) :
    IsShell (U z) := by
  obtain ⟨_,_,hU⟩ := hU
  cases hU with
  | fst X e hX hb he eq => exact (hX.twist (he.step_at z)).left.congr (eq z hz).symm
  | snd X e hX hb he eq => exact (hX.twist (he.step_at z)).right.congr (eq z hz).symm

theorem MovesOn.isShell [ShellAPI] (hU : MovesOn S V U) {z} (hz : pt z ∈ V) :
    IsShell (U z) := hU.presented.isShell hz

theorem OMovesOn.valid [∀ i, Finite (L i)] [∀ i, PPower p (L i)] [ShellAPI]
    (hF : OMovesOn s S V F) {z} (hz : pt z ∈ V) : (s.geom p L).valid (F z) := by
  obtain ⟨a,b,h⟩ := hF.bounded
  exact ⟨a,b,hF.moves.mp (h.mono fun _ hi m => ⟨m.isShell hz,hi z hz⟩)⟩

theorem _root_.OAI.NumberTheory.Langlands.Study.MRegOn.eventually_sub_mem_qshift
    {M : Type} [AddCommGroup M] [Module A M] [PPower p M]
    {f : K → M} (hf : S.MRegOn V f) (h : V ⊆ S.region)
    {z} (hz : pt z ∈ V) (q : ℚ) :
    ∀ᶠ y in 𝓝 z, inc p M (f y - f z) ∈ qshift q (std p M) := by
  by_cases hq : q ≤ 0
  · exact Eventually.of_forall fun _ =>
      qshift_anti hq (by rw [qshift_zero]; exact ⟨_,rfl⟩)
  obtain ⟨n,hn⟩ := PPower.exists_kill (p:=p) (D:=M)
  have sub : boxRect p n q • (⊤ : Submodule A M) ≤ (qshift q (std p M)).comap (inc p M) := by
    refine Submodule.smul_le.mpr ?_
    intro r hr x _
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hr
    rw [add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hn, smul_zero, zero_add,
      mul_smul, Submodule.mem_comap, map_smul, map_smul, ← qmul_of_nonneg (not_le.mp hq).le]
    exact Submodule.smul_mem _ b (qmul_mem_qshift.mpr ⟨_,rfl⟩)
  exact (hf.eventually_sub_mem_rect h hz n q).mono fun y hy => sub hy

variable {e : ℝ → Tilt p (Cp p) → DA p D ≃ₗ[AinfC p] DA p D}

theorem IsoOn.eventually_sub_mem_qshift (he : IsoOn S V e) (h : V ⊆ S.region)
    {z} (hz : pt z ∈ V) (q r : ℚ) :
    ∀ᶠ y in 𝓝 z, ∀ u ∈ I, ∀ x ∈ qshift q (std p (DA p D)),
      locMap (e u y).toLinearMap x - locMap (e u z).toLinearMap x ∈
        qshift r (std p (DA p D)) := by
  have ev : ∀ᶠ y in 𝓝 z, ∀ f ∈ e '' I, ∀ d,
      inc p (DA p D) ((f y) (DA.ι p d) - (f z) (DA.ι p d)) ∈
        qshift (r-q) (std p (DA p D)) := by
    rw [he.step.finite_image.eventually_all]
    rintro _ ⟨u,hu,rfl⟩
    exact eventually_all.mpr fun d => (he.reg u hu _).eventually_sub_mem_qshift h hz _
  filter_upwards [ev] with y hy u hu
  specialize hy (e u) ⟨u,hu,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [map_qmul, map_qmul, locMap_inc, locMap_inc, ← map_sub, ← map_sub]
  rw [show qshift r (std p (DA p D)) = qshift q (qshift (r-q) (std p (DA p D))) by
    rw [← qshift_add, add_sub_cancel], qmul_mem_qshift]
  change inc p _ (e u y x - e u z x) ∈ _
  induction x using DA.induction_on with
  | smul a d =>
    rw [map_smul, map_smul, ← smul_sub, map_smul]
    exact Submodule.smul_mem _ a (hy _)
  | add x x' ih ih' =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact add_mem ih ih'

theorem IsoOn.eventually_twist (he : IsoOn S V e) (h : V ⊆ S.region)
    {z} (hz : pt z ∈ V) {X : DShell p D} (hX : IsShell X) :
    ∀ᶠ y in 𝓝 z, EqOn (twist (fun u => e u y) X) (twist (fun u => e u z) X) I := by
  obtain ⟨a,b,hb⟩ := bounded_iff_bDepth.mp hX.bounded
  obtain ⟨q,hq⟩ := exists_depth_lt p a
  obtain ⟨r,hr⟩ := exists_lt_depth p b
  filter_upwards [he.eventually_sub_mem_qshift h hz q r] with y hy u hu
  have hw := (hb hu).mono hq.le hr.le
  have hsub (w) : twist (fun u => e u w) X u ≤ qshift q (std p (DA p D)) :=
    (between_q.mp (hw.comap (comap_std_equiv (e u w)))).2
  ext x
  by_cases hx : x ∈ qshift q (std p (DA p D))
  · have hd := (between_q.mp hw).1 (hy u hu x hx)
    simp only [twist, Submodule.mem_comap]
    constructor
    · intro hm; simpa using sub_mem hm hd
    · intro hm; simpa using add_mem hd hm
  · exact iff_of_false (fun hm => hx (hsub y hm)) (fun hm => hx (hsub z hm))

theorem PresentedOn.locallyConstant (hU : PresentedOn S V U)
    (h : V ⊆ S.region) (hV : IsOpen V) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, EqOn (U y) (U z) I := by
  have ev : ∀ᶠ y in 𝓝 z, pt y ∈ V :=
    continuous_pt.continuousAt (hV.mem_nhds hz)
  obtain ⟨_,_,hU⟩ := hU
  cases hU with
  | fst X e hX hb he eq =>
    filter_upwards [ev, he.eventually_twist h hz hX] with y hy htw u hu
    rw [eq y hy hu, eq z hz hu, left, left, restrict, restrict, htw hu]
  | snd X e hX hb he eq =>
    filter_upwards [ev, he.eventually_twist h hz hX] with y hy htw u hu
    rw [eq y hy hu, eq z hz hu, right, right, project, project, htw hu]

end OAI.NumberTheory.Langlands.Digit

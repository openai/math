module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SlidePass
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-! # Gate lift -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
variable {c : Alto B i} {V : Finset c.K.Places} {e : ℝ}
    {t : Fin d → ℝ} (s : c.chart.Slide ct U V e)

variable {cr : Y.Crest ct}

private lemma Desk.clear (k : Desk P Z B N) (v : Atrium H)
    (correct : cr.Correct P) (ht : N.Level i.val t)
    (pos : 0 < e)
    (w) (hw : w ∈ V) (q) (hq : q ∈ B) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ a : c.chart.Arc ct V e, LegsBound a.Γ V b → Bowed a t →
      ∀ z : a.Spot, (a.Γ.branch z).w = w →
      ∀ d ∈ c.b.event r, ∀ f y, cr.friend a z d f y →
      ∀ g, q.point g = ct.pt d f y → q.point g ∈ Z →
      ∀ j, q.sight g j ≤ Real.exp (-advance c t w (a.Γ.leg w (Berk.pt z)) j) := by
  by_contra l
  obtain ⟨r,lim,bad⟩ := exists_seq_forall_of_frequently (not_eventually.1 l)
  push Not at bad
  choose a h bow z leg d hd f y fr g hg tube j lt using bad
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  let s : c.chart.Slide ct U V e :=
    ⟨pos,a,z,fun b hp =>
      ((lim.mono_left (Ultrafilter.of_le _)).eventually
        (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp))).mono
        fun n m w hw p => (h n w hw p).trans m⟩
  obtain ⟨T⟩ := TwoStage.nonempty F U
  obtain ⟨n,m⟩ := (k.slide_pass T s v correct ht bow w hw (.of_forall leg)
    (.of_forall hd) (.of_forall fr) hq g (.of_forall hg) (.of_forall tube)).exists
  exact (lt n).not_ge (m _)

lemma Workshop.liftGate (k : Workshop W ct P Z B N ℓ m u) (v : Atrium H)
    (correct : cr.Correct P) (ht : N.Level i.val t) (pos : 0 < e) :
    ∃ b > 0, ∀ a : c.chart.Arc ct V e, LegsBound a.Γ V b → Bowed a t →
      ∀ j : R.JAll, op j • ℓ ∈ c.b.event r →
      ∀ g, W.Joined cr a (op j • ℓ) g →
      ∀ w ∈ V, ∀ z : a.Spot, 0 < a.Γ.leg w (Berk.pt z) →
      profile B ct W ℓ u m (advance c t w (a.Γ.leg w (Berk.pt z))) ≤ u (j • g z) := by
  obtain ⟨b,clear,hb⟩ := (((eventually_all_finset V).mpr fun w h =>
    (eventually_all_finite k.finite).mpr (k.toDesk.clear v correct ht pos w h)).and
      self_mem_nhdsWithin).exists
  refine ⟨b,hb,fun a hb bow j ev g jo w hw z hz => ?_⟩
  rcases lt_or_ge (u (j • g z)) m with l|l
  · rw [a.Γ.leg_pt hw] at hz
    split at hz
    case isFalse => exact (lt_irrefl _ hz).elim
    rename_i e
    obtain ⟨f,y,has,fr⟩ := jo z
    have tube := k.tube j has l
    obtain ⟨p,h,x,hx⟩ := k.here tube
    exact k.lower j has h hx
      (clear w hw p h a hb bow z e.symm _ ev _ _ fr x hx (hx.symm ▸ tube))
  exact (k.stop _).trans l

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

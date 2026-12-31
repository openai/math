module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill.Energy
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.ChamberSetup
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Trade
import OAI.NumberTheory.Langlands.BandBasic

/-!
# Quoting all necessary markers

From repair in a chamber on a single finite label to a general ticket.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT _root_.NumberField Filter

private lemma single (M : Mill) [M.Energy] (fair : ∀ R : Request, R.M = M → R.Fair)
    (K : GField) (f : K →+* M.P) (g : K.G)
    {a b h w : ℝ} (ab : a < b) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (mode : b-a ≤ 1/2 ∨ (K.d = 1 ∧ ∃ k : ℕ, b-a = k * M.net.web.L)) :
    Quote ((M.desk K f).box (.one g a b) 1 h) w (toll M.net.web K a b h w) := by
  intro x uses fits
  let e : (i : Option M.ι) → Echo (M.net.b i).geo (𝓞 K) :=
    (M.desk K f).box (.one g a b) 1 h
  refine ⟨_,le_rfl,fun i => {(e i).ask x},fun i => ⟨Set.finite_singleton _,?_⟩,?_,?_⟩
  · rintro t (rfl : t = _)
    exact uses.map (e i).display.map
  · intro i
    change ((fun m : Model (M.net.b i) => m.Ear (e i) x) = _)
    funext m
    simp only [allTests,Set.mem_singleton_iff,forall_eq]
    exact propext ⟨Model.Ear.has,fun h => ⟨m.tap_zero uses,h⟩⟩
  · intro X d y z low act lo st
    let R : Request :=
      { M, K, f, g, a, b, ab, mode, X, w, hw
        x := x ∘ d
        fits := fun _ => fits _ }
    obtain ⟨q,m,r,c⟩ := fair R rfl h hh y z low
      (fun i => ((e (some i)).display_rep.reads_iff (low i)).mpr (act i _ rfl)) lo st
    refine ⟨q,m,?_,c⟩
    rintro t (rfl : t = _)
    exact ((e none).display_rep.reads_iff (m.maint.low lo)).mp r

public theorem tickets (energy : ∀ M : Mill, M.Energy)
    (fair : ∀ (R : Request), Chamber R → R.Fair) :
    ∀ᶠ s in atTop, ∀ M : Mill, M.R = s →
      (∀ K f, (M.desk K f).Tickets) ∧ ∀ f, (M.desk ⊥ f).WideTickets := by
  filter_upwards [chambers] with _ c M s
  have h (R : Request) (e : R.M = M) : R.Fair :=
    (c R (by rw [e,s])).elim (fair R)
  refine ⟨fun K f g a b t w ab short hh hw => single M h K f g ab hh hw (.inl short),?_⟩
  intro f a b t w ab len hh hw
  have e : Band.Ico a b = Band.one (1 : Q.G) a b := le_antisymm
    (fun _ ht => ⟨ht,subsingleton_Q_G.allEq ..⟩)
    (Band.one_le_Ico ..)
  rw [e]
  exact single M h _ _ _ ab hh hw (.inr ⟨d_Q,len⟩)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

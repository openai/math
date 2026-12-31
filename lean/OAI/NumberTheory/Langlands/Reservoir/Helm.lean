module
public import OAI.NumberTheory.Langlands.Cutter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Gimbal

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory

variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop}
  {v : Skiff I D} (x : v.Trim H) (k : H.Oar)
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff
local notation "[" X "]ₘ" => A.moored H.st.U X

variable {C : TriCat.{0}} (y : (H.grove.seeds eff).Rep C)

variable {T : H.thread → C ⥤ C} (g : x.Gimbal k.clear y T)



lemma helm_port (X Y V : A.N) (f : A.W.Mat X Y) :
    floodLine A x k y _ _ (A.R.active.wr f V) ≫ (g.lift [Y]ₘ [V]ₘ).hom =
      (g.lift [X]ₘ [V]ₘ).hom ≫ (T [V]ₘ).map (floodLine A x k y X Y f) := by
  let a := A.fleet U X Y (fun _ => f)
  have h (r : Arr ([X]ₘ ⊗ₒ [V]ₘ) ([Y]ₘ ⊗ₒ [V]ₘ)) (hr : r = right (k.move a) [V]ₘ) (s) :
      x.ply k.clear y _ _ r s ≫ (g.lift [Y]ₘ [V]ₘ).hom =
        (g.lift [X]ₘ [V]ₘ).hom ≫ (T [V]ₘ).map (floodLine A x k y X Y f) := by
    subst r
    exact g.port _ _ _ _ (k.secure a) s
  exact h _ (funext fun i => A.R.stored.move_wr (k.m i) f V) (k.secure _)


lemma helm_starboard (V W : A.N) (f : A.W.Mat V W) (hf : A.R.stored.Supports ⊥ f) :
    ∃ τ : T [V]ₘ ⟶ T [W]ₘ, ∀ X,
      floodLine A x k y (X ⊗ₒ V) (X ⊗ₒ W) (A.R.active.wl X f) ≫ (g.lift [X]ₘ [W]ₘ).hom =
        (g.lift [X]ₘ [V]ₘ).hom ≫ τ.app _ := by
  obtain ⟨m, hm⟩ := A.bench_maximal (X := V) (Y := W) f hf
  let w := (U).spoolMor (fun _ => A.bench.spoolData) [V]ₘ [W]ₘ (fun _ => m)
  obtain ⟨τ, hτ⟩ := g.starboard _ _ w
  refine ⟨τ, fun X => ?_⟩
  have h (r : Arr ([X]ₘ ⊗ₒ [V]ₘ) ([X]ₘ ⊗ₒ [W]ₘ)) (hr : r = left [X]ₘ (wire w)) (s) :
      x.ply k.clear y _ _ r s ≫ (g.lift [X]ₘ [W]ₘ).hom =
        (g.lift [X]ₘ [V]ₘ).hom ≫ τ.app _ := by
    subst r
    exact hτ _ s
  apply h
  funext i
  suffices A.R.stored.move (k.m i) (A.R.active.wl X f) =
      A.R.active.wl X (A.bench.F.map m) from this
  rw [Stored.move_wl, hm, hf.fix]
  · rfl
  · intro r hr; rw [le_bot_iff.mp hr, A.S.act_bot, A.S.act_bot]

end OAI.NumberTheory.Langlands.Reservoir

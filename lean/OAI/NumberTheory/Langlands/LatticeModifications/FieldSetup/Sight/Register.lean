module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Fr.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-!
# Register the shutter pose in split columns
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Matrix Coil Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {s : Bool} {p : Nat.Primes}
  (m : Mosaic (a.arr s).word) (l : m.Levels) {D : Type} [CommRing D] (δ : m.Bases D)

variable (d : S.Dial) (hi j : ℝ) (Λ : Period S.Main)

def register : S.Silver D where
  Λ := Λ
  lo := shutter-j
  hi := hi-j
  basis u := bases a s d m l δ (u+j)
  power u := power a s d m l (u+j)

lemma register_step : (register m l δ d hi j Λ).Step :=
  ⟨(bases_step ..).stepOn,(power_step ..).stepOn⟩

private lemma twist_mate (k : ℤ) (t : ℝ) {x y : Fr p S.Main}
    (h : ∀ e, Fr.Mate e x y) : Fr.Mate t (twist p k x) (twist p k y) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  obtain ⟨e,rfl⟩ : ∃ e, t = (p.val : ℝ)^k*e :=
    ⟨_,(mul_div_cancel₀ _ (zpow_pos hp k).ne').symm⟩
  rw [Fr.Mate,twist_subAt,twist_subAt]
  exact h e

private lemma fully {x y : Traj p S.Main} (h : x.Λ = y.Λ)
    (hm : ∀ e u, Fr.Mate e (x.M u) (y.M u)) :
    x.Fully y 1 := by
  intro D
  refine ⟨1,⟨?_,?_,?_⟩,?_⟩
  · rw [h]; exact .refl _
  · intro u _
    simpa using (hm _ u).1
  · intro u _
    simpa using (hm _ u).2
  · simp [h, Period.trans]

variable [HaveBridge] (L : S.Scope p) (f : D →+* AinfC p)
local notation "φ" => (RingHom.comp (algebraMap _ (FrameC p)) f)

private lemma mate_coef (t : ℝ) (g : GL S.Main D) :
    Fr.Mate t (L.Bf⁻¹ * GeneralLinearGroup.map φ g) 1 := by
  have h : Fr.Mate t L.Bf 1 := Fr.mate_one_iff.mpr ⟨L.bridge.int _,L.bridge.intInv _⟩
  refine (Fr.Mate.unit ?_ _).trans h.unit_inv
  rw [Fr.mate_one_iff,← map_inv]
  have hi (u : GL S.Main D) : Fr.IntM (p := p) t
      (GeneralLinearGroup.map φ u).val :=
    fun i j => ⟨f (u.val i j), by
      change φ (u.val i j) - φ (u.val i j) ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _⟩
  exact ⟨hi _,hi _⟩

variable {d hi}

private lemma mate_register (h : Cut a s p d hi)
    (t : ℝ) {u} (hu : shutter-j < u) :
    Fr.Mate t ((register m l δ d hi j Λ).frame L φ u) (arc a s d m l δ φ L (u+j)) := by
  rw [Silver.frame]
  split
  · rw [h.arc_at]
    exact ((mate_coef ..).unit_inv.unit _).symm
  · rename_i hn
    rw [h.arc_clear m l δ φ L (show hi < u+j from
      sub_lt_iff_lt_add.mp (not_le.mp (fun hu' => hn ⟨hu,hu'⟩)))]
    exact .refl _

variable {m l δ Λ L f}

lemma Aligned.reads {X : L.Plate a s} (hx : Aligned m l δ φ X)
    (h : Cut a s p d hi)
    (hΛ : Λ = X.mainΛ d)
    (hiΛ : Period.lat (Λ.fin p) = Period.lat 1)
    {y : Traj p S.Main} (hy : (X.path d none j).Fully y 1) :
    (register m l δ d hi j Λ).Reads L φ y := by
  refine ⟨?_,hiΛ,?_⟩
  · change hi-j ≤ shutter-j + logP p
    linarith [h.span]
  · have g : ((register m l δ d hi j Λ).traj L φ).Fully (X.path d none j) 1 := by
      refine fully hΛ (fun t u => ?_)
      let k := after p (shutter-j) u
      change Fr.Mate _ (twist p k _) (X.mainM d (u+j))
      rw [hx.frame h (u+j) k (after_move ..),add_right_comm u]
      exact twist_mate _ _ (fun e => mate_register _ _ _ _ _ _ _ h _ (after_lt ..))
    simpa only [one_mul] using g.trans hy

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

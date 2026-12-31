module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Calibration
import OAI.NumberTheory.Langlands.ChipGlass
import OAI.NumberTheory.Langlands.EN.Env.EnvFinal

/-! Existence of the audio package from cell scanning. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

open MT

attribute [local instance] Env.proved
attribute [local instance] Bank.Radial.control Bank.Radial.split

variable (B : Bank) [B.Radial] {h : ℝ} {U V : AL}

private theorem relabel (e : U ≃+ V) (x : Em B.geo U) (y : Em B.geo V)
    (hy : InTemp h y) (p : Pulls x y e) :
    x.state = push (⟨e.symm.toEquiv, trivial⟩ : Lab.Gate V.lab U.lab) y.state := by
  let g : ALab.ApproxGate B.geo.nulls U V :=
    .exact _ ⟨e.toEquiv, trivial⟩ (map_add e)
  let f : U.Hom V := ⟨e, trivial⟩
  rw [← (pulls_iff _ _ f).mp p]
  change (y.pull _ g.fwd 0).state = _
  rw [Em.pull_of_gate, sup_eq_right.mpr ?_]
  · rfl
  · rw [← Em.act_le]
    simpa using hy.1

local notation "S" => B.geo.socket

public theorem audio (hh : 0 ≤ h) : Nonempty (Audio B.geo h) :=
  ⟨{ refl := fun _ ↦ le_rfl
     trans := le_trans
     antisymm := le_antisymm
     interval := fun _ ↦ Em.c_le_c _ _ hh
     cat := (S).W.D
     ℓ := len _
     faithful := len_faithful _
     dual := fun U ↦ (S).W.eval h ((S).cell U)
     play := (S).scan h _
     range := by
       intro U x
       simp only [InTemp, Em.c_zero]
       constructor
       · rintro ⟨X,rfl⟩
         refine ⟨(S).scan_nonneg .., ?_⟩
         simpa only [max_eq_right hh] using! (S).scan_le h _ X
       · rintro ⟨lo,hi⟩
         exact ⟨_, (S).scan_load h U lo (by rwa [max_eq_right hh])⟩
     le := fun _ _ ↦ (S).scan_le_scan ..
     length := fun _ ↦ ((S).rk_scan ..).symm
     cast := ((S).W.eval h).mapHom _ _ |>.comp (S).castMap
     id := fun _ ↦ (S).castAt_id ..
     comp := fun _ _ ↦ (S).castAt_comp ..
     short := (S).cast_short h
     sees := fun _ _ _ ↦ (S).sees_scan ..
     pull := by
       intro U V f x Y
       refine (pulls_iff x _ ⟨f,trivial⟩).trans (eq_comm.trans ?_)
       exact Iff.of_eq (congrArg (x = ·) ((S).scan_push h f Y).symm)
     relabel := relabel B
     trivial_reads := by
       intro U _ D z a
       rw [show a = fun _ ↦ 0 from Subsingleton.elim ..]
       exact emit_zero ..
     pair := by
       intro U V x y hx hy
       refine ⟨x.pair y, ⟨?_,?_⟩, rfl, fun z a ↦ ?_⟩
       · exact (Em.pair_c 0).ge.trans (Em.pair_mono hx.1 hy.1)
       · exact (Em.pair_mono hx.2 hy.2).trans (Em.pair_c h).le
       · exact Em.emit_pair_iff (f := ⟨a,trivial⟩) (x := x) (y := y) }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
